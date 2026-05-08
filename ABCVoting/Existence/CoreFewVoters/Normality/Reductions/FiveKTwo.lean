import ABCVoting.Existence.CoreFewVoters.Normality.Reductions.CardBounds

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

theorem residual_card_five_k_two_utility_ge_one_of_integralizable_deletions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk2 : k = 2)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hdelete :
      ∀ i0 : V, u i0 = 0 → TypeIntegralizable (deleteVoterInstance inst i0))
    (hcount45 : availableTypeCount inst = 4 ∨ availableTypeCount inst = 5)
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ i : V, 1 ≤ u i := by
  exact
    residual_utility_lower_bound_one_of_integralizable_deletions
      inst u x hunonneg hxfeas hxu hone hdelete hno_cert

lemma exists_availableType_card_ge_three_of_five_k_two
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V)
    (hk2 : k = 2)
    (hV : Fintype.card V = 5)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu_one : ∀ i : V, (1 : ℝ) ≤ typeFractionalUtility x i) :
    ∃ R : Finset V, R ∈ availableTypes inst ∧ 3 ≤ R.card := by
  by_contra hnot
  push_neg at hnot
  have hsum_util_lower : (5 : ℝ) ≤ ∑ i : V, typeFractionalUtility x i := by
    calc
      (5 : ℝ) = ∑ _i : V, (1 : ℝ) := by simp [hV]
      _ ≤ ∑ i : V, typeFractionalUtility x i := by
        exact Finset.sum_le_sum (fun i _ => hxu_one i)
  have hsum_util_upper : (∑ i : V, typeFractionalUtility x i) ≤ 4 := by
    rw [sum_typeFractionalUtility_eq_weighted_sum x]
    calc
      (∑ R : Finset V, (R.card : ℝ) * x R) =
          ∑ R ∈ availableTypes inst, (R.card : ℝ) * x R := by
        symm
        apply Finset.sum_subset
        · intro R _
          simp
        · intro R _ hRnot
          simp [typeFractional_eq_zero_of_not_available inst x R hxfeas hRnot]
      _ ≤ ∑ R ∈ availableTypes inst, (2 : ℝ) * x R := by
        apply Finset.sum_le_sum
        intro R hR
        have hcard_le : R.card ≤ 2 := by
          have h := hnot R hR
          omega
        have hcard_real : (R.card : ℝ) ≤ 2 := by
          exact_mod_cast hcard_le
        have hxnonneg : 0 ≤ x R := (hxfeas.1 R).1
        nlinarith
      _ = 2 * ∑ R ∈ availableTypes inst, x R := by
        rw [← Finset.mul_sum]
      _ ≤ 4 := by
        have hsum_x_le : ∑ R ∈ availableTypes inst, x R ≤ 2 := by
          rw [← sum_typeFractional_eq_sum_availableTypes inst x hxfeas]
          simpa [hk2] using hxfeas.2
        nlinarith
  linarith

lemma exists_covering_pair_of_card_four_type_five
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V)
    (hV : Fintype.card V = 5)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu_one : ∀ i : V, (1 : ℝ) ≤ typeFractionalUtility x i)
    (R : Finset V) (_hR : R ∈ availableTypes inst) (hRcard : R.card = 4) :
    ∃ S : Finset V,
      S ∈ availableTypes inst ∧ ∀ i : V, i ∈ R ∨ i ∈ S := by
  have hcomp_card : ((Finset.univ : Finset V) \ R).card = 1 := by
    rw [Finset.card_sdiff]
    have hRuniv : R ∩ (Finset.univ : Finset V) = R := by simp
    rw [hRuniv, Finset.card_univ, hV, hRcard]
  rcases Finset.card_eq_one.mp hcomp_card with ⟨i0, hi0comp⟩
  have hutil_pos : 0 < typeFractionalUtility x i0 := by
    exact lt_of_lt_of_le zero_lt_one (hxu_one i0)
  rcases exists_type_pos_weight_of_fractionalUtility_pos x i0
      (fun S => (hxfeas.1 S).1) hutil_pos with
    ⟨S, hi0S, hxSpos⟩
  have hSavail : S ∈ availableTypes inst := by
    rw [mem_availableTypes_iff]
    by_contra hnotpos
    have hsupply0 : supply inst S = 0 := Nat.eq_zero_of_not_pos hnotpos
    have hxle0 : x S ≤ 0 := by
      simpa [hsupply0] using (hxfeas.1 S).2
    linarith
  refine ⟨S, hSavail, ?_⟩
  intro j
  by_cases hjR : j ∈ R
  · exact Or.inl hjR
  · have hjcomp : j ∈ (Finset.univ : Finset V) \ R := by simp [hjR]
    have hj_eq : j = i0 := by
      have : j ∈ ({i0} : Finset V) := by
        simpa [hi0comp] using hjcomp
      simpa using this
    exact Or.inr (by simpa [hj_eq] using hi0S)

lemma exists_covering_pair_of_card_three_type_five_k_two
    (inst : ABCInstance V C k)
    (x : TypeFractionalCommittee V)
    (hk2 : k = 2)
    (hV : Fintype.card V = 5)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu_one : ∀ i : V, (1 : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hanti : AvailableTypesAntichain inst)
    (hno_singletons : ∀ i : V, ({i} : Finset V) ∉ availableTypes inst)
    (hno_universal : (Finset.univ : Finset V) ∉ availableTypes inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (R : Finset V) (hR : R ∈ availableTypes inst) (hRcard : R.card = 3) :
    ∃ S : Finset V,
      S ∈ availableTypes inst ∧ ∀ i : V, i ∈ R ∨ i ∈ S := by
  have hcomp_card : ((Finset.univ : Finset V) \ R).card = 2 := by
    rw [Finset.card_sdiff]
    have hRuniv : R ∩ (Finset.univ : Finset V) = R := by simp
    rw [hRuniv, Finset.card_univ, hV, hRcard]
  rcases Finset.card_eq_two.mp hcomp_card with ⟨p, q, hpq, hpqcomp⟩
  have hp_not_R : p ∉ R := by
    have hp_mem : p ∈ (Finset.univ : Finset V) \ R := by
      rw [hpqcomp]
      simp
    exact (Finset.mem_sdiff.mp hp_mem).2
  have hq_not_R : q ∉ R := by
    have hq_mem : q ∈ (Finset.univ : Finset V) \ R := by
      rw [hpqcomp]
      simp [hpq]
    exact (Finset.mem_sdiff.mp hq_mem).2
  by_cases hboth : ∃ S : Finset V, S ∈ availableTypes inst ∧ p ∈ S ∧ q ∈ S
  · rcases hboth with ⟨S, hS, hpS, hqS⟩
    refine ⟨S, hS, ?_⟩
    intro i
    by_cases hiR : i ∈ R
    · exact Or.inl hiR
    · have hicomp : i ∈ (Finset.univ : Finset V) \ R := by simp [hiR]
      have hi_pq : i ∈ ({p, q} : Finset V) := by
        simpa [hpqcomp] using hicomp
      simp at hi_pq
      rcases hi_pq with rfl | rfl
      · exact Or.inr hpS
      · exact Or.inr hqS
  · push_neg at hboth
    have hterm_le : ∀ S : Finset V,
        (if p ∈ S then x S else 0) + (if q ∈ S then x S else 0) ≤
          (if S = R then 0 else x S) := by
      intro S
      by_cases hSR : S = R
      · subst S
        simp [hp_not_R, hq_not_R]
      · by_cases hSavail : S ∈ availableTypes inst
        · by_cases hpS : p ∈ S <;> by_cases hqS : q ∈ S
          · exact False.elim (hboth S hSavail hpS hqS)
          · simp [hSR, hpS, hqS]
          · simp [hSR, hpS, hqS]
          · simp [hSR, hpS, hqS, (hxfeas.1 S).1]
        · have hxS0 := typeFractional_eq_zero_of_not_available inst x S hxfeas hSavail
          simp [hSR, hxS0]
    have hupper_le : typeFractionalUtility x p + typeFractionalUtility x q ≤
        ∑ S : Finset V, (if S = R then 0 else x S) := by
      unfold typeFractionalUtility
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun S _ => hterm_le S)
    have hsum_without_R : (∑ S : Finset V, (if S = R then 0 else x S)) =
        ∑ S ∈ (Finset.univ.erase R), x S := by
      rw [Finset.sum_ite]
      simp
      have hfilter : (Finset.univ.filter fun S : Finset V => ¬ S = R) =
          (Finset.univ.erase R) := by
        ext S
        simp [Finset.mem_erase]
      rw [hfilter]
      exact Finset.sum_erase_eq_sub
        (s := (Finset.univ : Finset (Finset V))) (f := x) (a := R) (Finset.mem_univ R)
    have hupper_lt : typeFractionalUtility x p + typeFractionalUtility x q < 2 := by
      have hxRpos : 0 < x R := (hxstrict R hR).1
      have hsum_all_le : ∑ S : Finset V, x S ≤ 2 := by
        simpa [hk2] using hxfeas.2
      have hwithout_eq : (∑ S ∈ (Finset.univ.erase R), x S) =
          ∑ S : Finset V, x S - x R := by
        exact Finset.sum_erase_eq_sub
          (s := (Finset.univ : Finset (Finset V))) (f := x) (a := R) (Finset.mem_univ R)
      rw [hsum_without_R, hwithout_eq] at hupper_le
      linarith
    have hlower : (2 : ℝ) ≤ typeFractionalUtility x p + typeFractionalUtility x q := by
      have hp := hxu_one p
      have hq := hxu_one q
      linarith
    linarith

theorem exists_covering_pair_card_five_k_two
    (inst : ABCInstance V C k)
    (x : TypeFractionalCommittee V)
    (hk2 : k = 2)
    (hV : Fintype.card V = 5)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu_one : ∀ i : V, (1 : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hanti : AvailableTypesAntichain inst)
    (hno_singletons : ∀ i : V, ({i} : Finset V) ∉ availableTypes inst)
    (hno_universal : (Finset.univ : Finset V) ∉ availableTypes inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hcount45 : availableTypeCount inst = 4 ∨ availableTypeCount inst = 5) :
    ∃ R S : Finset V,
      R ∈ availableTypes inst ∧
      S ∈ availableTypes inst ∧
      ∀ i : V, i ∈ R ∨ i ∈ S := by
  rcases exists_availableType_card_ge_three_of_five_k_two
      inst x hk2 hV hxfeas hxu_one with
    ⟨R, hR, hRlarge⟩
  have hRle4 : R.card ≤ 4 := by
    by_contra hnot
    have hge5 : 5 ≤ R.card := by omega
    have hle_univ : R.card ≤ Fintype.card V := by
      simpa using Finset.card_le_univ R
    have hRcard5 : R.card = 5 := by omega
    have hRuniv : R = (Finset.univ : Finset V) := by
      apply Finset.eq_univ_of_card
      simpa [hV] using hRcard5
    exact hno_universal (by simpa [hRuniv] using hR)
  by_cases hRcard3 : R.card = 3
  · rcases exists_covering_pair_of_card_three_type_five_k_two
        inst x hk2 hV hxfeas hxu_one hone hanti hno_singletons hno_universal hxstrict
        R hR hRcard3 with
      ⟨S, hS, hcover⟩
    exact ⟨R, S, hR, hS, hcover⟩
  · have hRcard4 : R.card = 4 := by omega
    rcases exists_covering_pair_of_card_four_type_five
        inst x hV hxfeas hxu_one R hR hRcard4 with
      ⟨S, hS, hcover⟩
    exact ⟨R, S, hR, hS, hcover⟩

theorem exists_selected_certificate_strict_zeroOne_card_five_k_two_of_integralizable_reductions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk2 : k = 2)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hdelete :
      ∀ i0 : V, u i0 = 0 → TypeIntegralizable (deleteVoterInstance inst i0))
    (hzero_step :
      ∀ (y : TypeFractionalCommittee V) (Rstar : Finset V),
        IsTypeFractionalFeasibleTotal inst y →
        (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i) →
        Rstar ∈ availableTypes inst → y Rstar = 0 →
          ∃ cstar : C, ∃ hkcard : k ≤ Fintype.card C - 1,
            candidateType inst cstar = Rstar ∧
              TypeIntegralizable (deleteCandidateInstance inst cstar hkcard))
    (hone_step :
      ∀ (y : TypeFractionalCommittee V) (Rstar : Finset V),
        IsTypeFractionalFeasibleTotal inst y →
        (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i) →
        Rstar ∈ availableTypes inst → 1 ≤ y Rstar →
          ∃ cstar : C,
            candidateType inst cstar = Rstar ∧
              TypeIntegralizable (removeCandidateInstance inst (by omega : 2 ≤ k) cstar))
    (hsize : ¬ availableTypeCount inst - 1 ≤ k) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  have hk : 2 ≤ k := by omega
  by_contra hno_cert
  have hcount_le_voters :=
    availableTypeCount_le_card_voters_of_strict_zeroOne_of_integralizable_boundary
      inst u x hxfeas hxu hone hunonneg hk hxstrict hzero_step hone_step hno_cert
  have hcount45 :=
    residual_card_five_k_two_count inst hk2 hV hcount_le_voters hsize
  have hanti : AvailableTypesAntichain inst :=
    availableTypes_antichain_of_strict_zeroOne_of_integralizable_boundary
      inst u x hxfeas hxu hone hunonneg hk hxstrict hzero_step hone_step hno_cert
  have hno_singletons : ∀ i : V, ({i} : Finset V) ∉ availableTypes inst :=
    no_singleton_availableType_of_residual_of_integralizable_deletions
      inst u x hunonneg hxfeas hxu hone hxstrict hanti hdelete hno_cert
  have hno_universal : (Finset.univ : Finset V) ∉ availableTypes inst :=
    no_universal_availableType_of_residual_of_integralizable_deletions
      inst u x (by omega) hunonneg hxfeas hxu hone hxstrict hanti hdelete hno_cert
  have hu_ge_one : ∀ i : V, 1 ≤ u i :=
    residual_card_five_k_two_utility_ge_one_of_integralizable_deletions
      inst u x hk2 hV hunonneg hxfeas hxu hone hxstrict hdelete hcount45 hno_cert
  have hxu_one : ∀ i : V, (1 : ℝ) ≤ typeFractionalUtility x i := by
    intro i
    exact le_trans (by exact_mod_cast hu_ge_one i) (hxu i)
  rcases exists_covering_pair_card_five_k_two
      inst x hk2 hV hxfeas hxu_one hone hanti hno_singletons hno_universal hxstrict hcount45 with
    ⟨R, S, hR, hS, hcover⟩
  have hRS : R ≠ S := by
    intro hEq
    have hRuniv : R = (Finset.univ : Finset V) := by
      ext i
      constructor
      · intro _hi
        simp
      · intro _hi
        rcases hcover i with hiR | hiS
        · exact hiR
        · simpa [hEq] using hiS
    exact hno_universal (by simpa [hRuniv] using hR)
  have hu_two : ∀ i : V, u i ≤ 2 := by
    intro i
    have hutil_le_two : typeFractionalUtility x i ≤ (2 : ℝ) := by
      have hbudget := typeFractionalUtility_le_budget inst x i hxfeas
      simpa [hk2] using hbudget
    have hui_real : (u i : ℝ) ≤ (2 : ℝ) := le_trans (hxu i) hutil_le_two
    exact_mod_cast hui_real
  have hhigh_available :
      ∀ i : V, 1 < u i → ∀ A : Finset V, A ∈ availableTypes inst → i ∈ A := by
    intro i hui_high A hA
    by_contra hiA
    have hutil_add_le :=
      typeFractionalUtility_add_weight_le_total_of_not_mem x i A (fun T => (hxfeas.1 T).1) hiA
    have htotal_le : ∑ T : Finset V, x T ≤ (2 : ℝ) := by
      simpa [hk2] using hxfeas.2
    have hxApos : 0 < x A := (hxstrict A hA).1
    have hutil_lt_two : typeFractionalUtility x i < (2 : ℝ) := by
      linarith
    have hui_ge_two_int : (2 : ℤ) ≤ u i := by omega
    have hui_ge_two : (2 : ℝ) ≤ (u i : ℝ) := by exact_mod_cast hui_ge_two_int
    linarith [hxu i]
  have hhigh_pair : ∀ i : V, 1 < u i → i ∈ R ∧ i ∈ S := by
    intro i hui_high
    exact ⟨hhigh_available i hui_high R hR, hhigh_available i hui_high S hS⟩
  exact hno_cert
    (exists_selected_certificate_of_two_cover_high_voters
      inst u R S (by omega) hR hS hRS hcover hu_two hhigh_pair)

end ABCVoting.Existence.CoreFewVoters
