import ABCVoting.Existence.CoreFewVoters.FewVoters

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-!
Compression from repeated voters to approval-set voter types.

The weighted/budgeted core remains internal to this namespace; the final theorem
targets the existing unweighted `ABCInstance.is_in_core`.
-/

/-- The compressed instance has one artificial voter per occurring approval set. -/
noncomputable def compressedInstance
    (inst : ABCInstance V C k) :
    ABCInstance (ApprovalSetType inst) C k where
  approves := fun A => A.1
  k_pos := inst.k_pos
  k_le_m := inst.k_le_m

/--
Compressed rational budget: each approval-set type receives the total equal
budget of all original voters of that type.
-/
noncomputable def compressedBudget
    [Nonempty V] (inst : ABCInstance V C k) :
    Budget (ApprovalSetType inst) k where
  amount := fun A =>
    ((votersWithApprovalSet inst A.1).card : ℚ) * (k : ℚ) / (Fintype.card V : ℚ)
  nonneg := by
    intro A
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  sum_amount := by
    have hpartition :
        (∑ A : ApprovalSetType inst, (votersWithApprovalSet inst A.1).card) =
          Fintype.card V := by
      rw [show (∑ A : ApprovalSetType inst, (votersWithApprovalSet inst A.1).card) =
          ∑ A ∈ approvalSets inst, (votersWithApprovalSet inst A).card by
        rw [show (Finset.univ : Finset (ApprovalSetType inst)) =
            (approvalSets inst).attach by
          ext A
          constructor
          · intro _
            exact Finset.mem_attach (approvalSets inst) A
          · intro _
            exact Finset.mem_univ A]
        exact (approvalSets inst).sum_attach
          (fun A : Finset C => (votersWithApprovalSet inst A).card)]
      unfold votersWithApprovalSet approvalSets
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    rw [show (∑ A : ApprovalSetType inst,
        ↑((votersWithApprovalSet inst A.1).card) * ↑k / ↑(Fintype.card V)) =
        (↑(∑ A : ApprovalSetType inst, (votersWithApprovalSet inst A.1).card) : ℚ) *
          ↑k / ↑(Fintype.card V) by
      rw [Nat.cast_sum]
      simp [div_eq_mul_inv, Finset.sum_mul]]
    rw [hpartition]
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
    have hcard_ne : (Fintype.card V : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hcard_pos)
    field_simp [hcard_ne]

/-- Cardinality of the compressed voter type is the number of approval sets. -/
theorem compressed_card_eq_approvalSets_card
    (inst : ABCInstance V C k) :
    Fintype.card (ApprovalSetType inst) = (approvalSets inst).card := by
  simp [ApprovalSetType]

/-- If the original profile has at most `r` approval sets, so does the compression. -/
theorem compressed_card_le_of_hasAtMostApprovalSets
    (inst : ABCInstance V C k) {r : ℕ}
    (hTypes : HasAtMostApprovalSets inst r) :
    Fintype.card (ApprovalSetType inst) ≤ r := by
  rw [compressed_card_eq_approvalSets_card]
  exact hTypes

/--
A budget-core committee for the compressed instance is a core committee for the
original unweighted profile.
-/
theorem is_in_core_of_compressed_budget_core
    [Nonempty V] (inst : ABCInstance V C k) (W : Finset C)
    (hcore : IsInBudgetCore (compressedInstance inst) (compressedBudget inst) W) :
    inst.is_in_core W := by
  intro S T l hS_sub hT_sub hl hlarge
  rcases hlarge with ⟨hlarge, hT_card⟩
  let Stypes : Finset (ApprovalSetType inst) :=
    S.image fun i => ⟨inst.approves i, by simp [approvalSets]⟩
  have hS_nonempty : S.Nonempty :=
    inst.l_large_nonempty S l hl Fintype.card_pos hlarge
  have hStypes_nonempty : Stypes.Nonempty := by
    rcases hS_nonempty with ⟨i, hi⟩
    exact ⟨⟨inst.approves i, by simp [approvalSets]⟩, by
      unfold Stypes
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  have hbudget : (T.card : ℚ) ≤ (compressedBudget inst).sum Stypes := by
    let count : ℕ := ∑ A ∈ Stypes, (votersWithApprovalSet inst A.1).card
    have hS_subset_union : S ⊆ Stypes.biUnion (fun A => votersWithApprovalSet inst A.1) := by
      intro i hi
      simp only [Finset.mem_biUnion]
      refine ⟨⟨inst.approves i, by simp [approvalSets]⟩, ?_, ?_⟩
      · unfold Stypes
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
      · simp [votersWithApprovalSet]
    have hS_le_count : S.card ≤ count := by
      unfold count
      exact le_trans (Finset.card_le_card hS_subset_union) Finset.card_biUnion_le
    have hlarge' : l * Fintype.card V ≤ S.card * k := by
      simpa [ABCInstance.is_l_large] using hlarge
    have hT_count : T.card * Fintype.card V ≤ count * k := by
      exact le_trans (Nat.mul_le_mul_right _ hT_card)
        (le_trans hlarge' (Nat.mul_le_mul_right k hS_le_count))
    have hsum_budget : (compressedBudget inst).sum Stypes =
        (count : ℚ) * (k : ℚ) / (Fintype.card V : ℚ) := by
      unfold Budget.sum compressedBudget count
      rw [show (∑ x ∈ Stypes,
          ↑((votersWithApprovalSet inst x.1).card) * ↑k / ↑(Fintype.card V)) =
          (↑(∑ x ∈ Stypes, (votersWithApprovalSet inst x.1).card) : ℚ) *
            ↑k / ↑(Fintype.card V) by
        rw [Nat.cast_sum]
        simp [div_eq_mul_inv, Finset.sum_mul]]
    rw [hsum_budget]
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
    have hcard_ne : (Fintype.card V : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hcard_pos)
    field_simp [hcard_ne]
    exact_mod_cast hT_count
  rcases hcore with ⟨_hW_sub, _hW_card, hstable⟩
  obtain ⟨A, hAStypes, hAutil⟩ :=
    hstable Stypes T (by intro A _hA; simp)
      (by simpa [compressedInstance] using hT_sub) hStypes_nonempty hbudget
  rcases Finset.mem_image.mp hAStypes with ⟨i, hiS, hiA⟩
  refine ⟨i, hiS, ?_⟩
  have hAi : A.1 = inst.approves i := by
    simpa using congrArg Subtype.val hiA.symm
  simpa [compressedInstance, hAi] using hAutil

/-- Core existence for profiles with at most five distinct approval sets. -/
theorem exists_core_of_at_most_five_approval_sets
    [Nonempty V] (inst : ABCInstance V C k)
    (hTypes : HasAtMostApprovalSets inst 5) :
    ∃ W : Finset C, W ⊆ inst.candidates ∧ W.card = k ∧ inst.is_in_core W := by
  have hVtypes : Fintype.card (ApprovalSetType inst) ≤ 5 :=
    compressed_card_le_of_hasAtMostApprovalSets inst hTypes
  obtain ⟨W, hW_sub, hW_card, hW_core⟩ :=
    exists_budget_core_of_card_voters_le_five
      (compressedInstance inst) (compressedBudget inst) hVtypes
  refine ⟨W, ?_, hW_card, is_in_core_of_compressed_budget_core inst W hW_core⟩
  simpa [compressedInstance] using hW_sub

end ABCVoting.Existence.CoreFewVoters
