import Mathlib.Combinatorics.SetFamily.LYM
import ABCVoting.Existence.CoreFewVoters.Normality.Reductions.CardBounds

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

set_option maxHeartbeats 1000000 in
-- The explicit six-edge case split for `Fin 4` is small but heartbeat-heavy.
lemma finite_covering_pair_fin_four_pairs
    (A : Finset (Finset (Fin 4)))
    (hAcard : A.card = 4)
    (hpairs : ∀ R : Finset (Fin 4), R ∈ A → R.card = 2) :
    ∃ R S : Finset (Fin 4), R ∈ A ∧ S ∈ A ∧ ∀ i : Fin 4, i ∈ R ∨ i ∈ S := by
  let p01 : Finset (Fin 4) := {0, 1}
  let p02 : Finset (Fin 4) := {0, 2}
  let p03 : Finset (Fin 4) := {0, 3}
  let p12 : Finset (Fin 4) := {1, 2}
  let p13 : Finset (Fin 4) := {1, 3}
  let p23 : Finset (Fin 4) := {2, 3}
  let P : Finset (Finset (Fin 4)) := {p01, p02, p03, p12, p13, p23}
  have hpair_cases : ∀ R : Finset (Fin 4), R.card = 2 → R ∈ P := by
    intro R hR
    fin_cases R <;> simp_all [P, p01, p02, p03, p12, p13, p23] <;> decide
  have hAsub : A ⊆ P := by
    intro R hR
    exact hpair_cases R (hpairs R hR)
  by_cases hcomp :
      (p01 ∈ A ∧ p23 ∈ A) ∨ (p02 ∈ A ∧ p13 ∈ A) ∨ (p03 ∈ A ∧ p12 ∈ A)
  · rcases hcomp with h | h | h
    · exact ⟨p01, p23, h.1, h.2, by intro i; fin_cases i <;> simp [p01, p23]⟩
    · exact ⟨p02, p13, h.1, h.2, by intro i; fin_cases i <;> simp [p02, p13]⟩
    · exact ⟨p03, p12, h.1, h.2, by intro i; fin_cases i <;> simp [p03, p12]⟩
  · push_neg at hcomp
    have hsum_eq : A.card = ∑ R ∈ P, if R ∈ A then (1 : ℕ) else 0 := by
      calc
        A.card = ∑ R ∈ A, (1 : ℕ) := Finset.card_eq_sum_ones A
        _ = ∑ R ∈ A, (if R ∈ A then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro R hR
          simp [hR]
        _ = ∑ R ∈ P, if R ∈ A then (1 : ℕ) else 0 := by
          exact Finset.sum_subset hAsub (by intro R _hRP hRnotA; simp [hRnotA])
    have hsum_le : (∑ R ∈ P, if R ∈ A then (1 : ℕ) else 0) ≤ 3 := by
      by_cases h01 : p01 ∈ A <;> by_cases h23 : p23 ∈ A <;>
      by_cases h02 : p02 ∈ A <;> by_cases h13 : p13 ∈ A <;>
      by_cases h03 : p03 ∈ A <;> by_cases h12 : p12 ∈ A <;>
      simp [P, p01, p02, p03, p12, p13, p23, h01, h23, h02, h13, h03, h12]
        at hcomp ⊢ <;>
      decide
    omega

lemma finite_covering_pair_fin_four
    (A : Finset (Finset (Fin 4)))
    (hAcard : A.card = 4)
    (hcard23 : ∀ R : Finset (Fin 4), R ∈ A → (R.card = 2 ∨ R.card = 3))
    (hdegree_pos : ∀ i : Fin 4, ∃ R ∈ A, i ∈ R) :
    ∃ R S : Finset (Fin 4), R ∈ A ∧ S ∈ A ∧ ∀ i : Fin 4, i ∈ R ∨ i ∈ S := by
  classical
  by_cases htri : ∃ R ∈ A, R.card = 3
  · rcases htri with ⟨R, hR, hRcard⟩
    have hcomp_card : Rᶜ.card = 1 := by
      rw [Finset.card_compl, hRcard]
      norm_num
    rcases Finset.card_eq_one.mp hcomp_card with ⟨i, hi⟩
    rcases hdegree_pos i with ⟨S, hS, hiS⟩
    refine ⟨R, S, hR, hS, ?_⟩
    intro j
    by_cases hjR : j ∈ R
    · exact Or.inl hjR
    · have hjcomp : j ∈ Rᶜ := by simp [hjR]
      have hji : j = i := by
        have : j ∈ ({i} : Finset (Fin 4)) := by simpa [hi] using hjcomp
        simpa using this
      exact Or.inr (by simpa [hji] using hiS)
  · push_neg at htri
    have hpairs : ∀ R : Finset (Fin 4), R ∈ A → R.card = 2 := by
      intro R hR
      rcases hcard23 R hR with hRcard | hRcard
      · exact hRcard
      · exact False.elim (htri R hR hRcard)
    exact finite_covering_pair_fin_four_pairs A hAcard hpairs

theorem exists_covering_pair_card_four
    (inst : ABCInstance V C k)
    (hV : Fintype.card V = 4)
    (hone : IsZeroOneSupply inst)
    (hanti : AvailableTypesAntichain inst)
    (hno_singletons : ∀ i : V, ({i} : Finset V) ∉ availableTypes inst)
    (hno_universal : (Finset.univ : Finset V) ∉ availableTypes inst)
    (hcount4 : availableTypeCount inst = 4)
    (hu_degree : ∀ i : V, 0 < voterTypeDegree inst i) :
    ∃ R S : Finset V,
      R ∈ availableTypes inst ∧
      S ∈ availableTypes inst ∧
      ∀ i : V, i ∈ R ∨ i ∈ S := by
  classical
  have hcard_eq : Fintype.card V = Fintype.card (Fin 4) := by simpa [hV]
  rcases (Fintype.card_eq.mp hcard_eq) with ⟨e⟩
  let φ : Finset V → Finset (Fin 4) := fun R => R.image e
  let A : Finset (Finset (Fin 4)) := (availableTypes inst).image φ
  have hφ_inj : Function.Injective φ := by
    intro R S hRS
    ext i
    have hi : e i ∈ φ R ↔ e i ∈ φ S := by rw [hRS]
    simpa [φ] using hi
  have hAcard : A.card = 4 := by
    dsimp [A]
    rw [Finset.card_image_of_injective _ hφ_inj]
    exact hcount4
  have hRcard23 : ∀ R : Finset V, R ∈ availableTypes inst → R.card = 2 ∨ R.card = 3 := by
    intro R hR
    have hle4 : R.card ≤ 4 := by
      have := Finset.card_le_univ R
      simpa [hV] using this
    have hne0 : R.card ≠ 0 := by
      intro h0
      have hRempty : R = ∅ := Finset.card_eq_zero.mp h0
      have hle1 : (availableTypes inst).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro S hS T hT
        have hReqS : R = S := hanti hR hS (by simp [hRempty])
        have hReqT : R = T := hanti hR hT (by simp [hRempty])
        exact hReqS.symm.trans hReqT
      have hcardAvail : (availableTypes inst).card = 4 := by
        simpa [availableTypeCount] using hcount4
      omega
    have hne1 : R.card ≠ 1 := by
      intro h1
      rcases Finset.card_eq_one.mp h1 with ⟨i, hi⟩
      exact hno_singletons i (by simpa [hi] using hR)
    have hne4 : R.card ≠ 4 := by
      intro h4
      have hRuniv : R = (Finset.univ : Finset V) := by
        apply Finset.eq_univ_of_card
        simpa [hV] using h4
      exact hno_universal (by simpa [hRuniv] using hR)
    omega
  have hAcard23 : ∀ T : Finset (Fin 4), T ∈ A → T.card = 2 ∨ T.card = 3 := by
    intro T hT
    dsimp [A, φ] at hT
    rcases Finset.mem_image.mp hT with ⟨R, hR, rfl⟩
    have hcard_image : (R.image e).card = R.card := by
      exact Finset.card_image_of_injective R e.injective
    rw [hcard_image]
    exact hRcard23 R hR
  have hAdeg : ∀ i : Fin 4, ∃ T ∈ A, i ∈ T := by
    intro i
    have hdeg := hu_degree (e.symm i)
    unfold voterTypeDegree at hdeg
    rcases Finset.card_pos.mp hdeg with ⟨R, hR⟩
    have hRavail : R ∈ availableTypes inst := (Finset.mem_filter.mp hR).1
    have hiR : e.symm i ∈ R := (Finset.mem_filter.mp hR).2
    refine ⟨φ R, ?_, ?_⟩
    · dsimp [A]
      exact Finset.mem_image.mpr ⟨R, hRavail, rfl⟩
    · dsimp [φ]
      exact Finset.mem_image.mpr ⟨e.symm i, hiR, by simp⟩
  rcases finite_covering_pair_fin_four A hAcard hAcard23 hAdeg with ⟨T, U, hT, hU, hcover⟩
  dsimp [A, φ] at hT hU
  rcases Finset.mem_image.mp hT with ⟨R, hR, rfl⟩
  rcases Finset.mem_image.mp hU with ⟨S, hS, hSimg⟩
  subst hSimg
  refine ⟨R, S, hR, hS, ?_⟩
  intro i
  have hc := hcover (e i)
  simpa [φ] using hc

lemma exists_availableType_not_mem_card_four
    (inst : ABCInstance V C k)
    (hV : Fintype.card V = 4)
    (hanti : AvailableTypesAntichain inst)
    (hcount4 : availableTypeCount inst = 4) :
    ∀ i : V, ∃ R : Finset V, R ∈ availableTypes inst ∧ i ∉ R := by
  classical
  intro i
  by_contra hnone
  push_neg at hnone
  let φ : Finset V → Finset {j : V // j ≠ i} := deleteVoterType i
  let A : Finset (Finset {j : V // j ≠ i}) := (availableTypes inst).image φ
  have hφ_inj_on : Set.InjOn φ (availableTypes inst : Set (Finset V)) := by
    intro R hR S hS hRS
    ext j
    by_cases hji : j = i
    · subst j
      exact ⟨fun _ => hnone S hS, fun _ => hnone R hR⟩
    · let j' : {j : V // j ≠ i} := ⟨j, hji⟩
      have hj := congrArg (fun T : Finset {j : V // j ≠ i} => j' ∈ T) hRS
      simpa [φ, j'] using hj
  have hAcard : A.card = 4 := by
    dsimp [A]
    rw [Finset.card_image_of_injOn]
    · simpa [availableTypeCount] using hcount4
    · exact hφ_inj_on
  have hAanti : IsAntichain (fun X Y : Finset {j : V // j ≠ i} => X ≤ Y) (A : Set _) := by
    rw [isAntichain_iff_forall_not_lt]
    intro X hX Y hY hXY
    dsimp [A, φ] at hX hY
    rcases Finset.mem_image.mp hX with ⟨R, hR, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨S, hS, hSproj⟩
    subst hSproj
    have hsub : R ⊆ S := by
      intro j hjR
      by_cases hji : j = i
      · subst j
        exact hnone S hS
      · let j' : {j : V // j ≠ i} := ⟨j, hji⟩
        have hjproj : j' ∈ deleteVoterType i R := by
          simpa [j'] using hjR
        have hjSproj : j' ∈ deleteVoterType i S := hXY.1 hjproj
        simpa [j'] using hjSproj
    have hRS : R = S := hanti hR hS hsub
    have hproj_eq : deleteVoterType i R = deleteVoterType i S := by rw [hRS]
    exact hXY.2 (by rw [hproj_eq])
  have hsperner := IsAntichain.sperner hAanti
  have hsubcard : Fintype.card {j : V // j ≠ i} = 3 := by
    calc
      Fintype.card {j : V // j ≠ i} = Fintype.card V - 1 := Set.card_ne_eq i
      _ = 3 := by omega
  rw [hAcard, hsubcard] at hsperner
  norm_num at hsperner

theorem residual_card_four_degree_pos_of_integralizable_deletions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hV : Fintype.card V = 4)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hdelete :
      ∀ i0 : V, u i0 = 0 → TypeIntegralizable (deleteVoterInstance inst i0))
    (hcount4 : availableTypeCount inst = 4)
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ i : V, 0 < voterTypeDegree inst i := by
  intro i
  have hge :=
    residual_utility_lower_bound_one_of_integralizable_deletions
      inst u x hunonneg hxfeas hxu hone hdelete hno_cert i
  have hui_pos : 0 < u i := by omega
  exact voterTypeDegree_pos_of_fractionalUtility_pos inst x i hxfeas
    (lt_of_lt_of_le (by exact_mod_cast hui_pos) (hxu i))

theorem residual_card_four_utility_le_one_of_integralizable_deletions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hV : Fintype.card V = 4)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hdelete :
      ∀ i0 : V, u i0 = 0 → TypeIntegralizable (deleteVoterInstance inst i0))
    (hanti : AvailableTypesAntichain inst)
    (hk2 : k = 2)
    (hcount4 : availableTypeCount inst = 4)
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ i : V, u i ≤ 1 := by
  intro i
  have hmissing : ∀ i : V, ∃ R : Finset V, R ∈ availableTypes inst ∧ i ∉ R :=
    exists_availableType_not_mem_card_four inst hV hanti hcount4
  have hle :=
    residual_utility_upper_bound_k_sub_one_of_missing_type
      inst u x hxfeas hxu hxstrict hmissing i
  rw [hk2] at hle
  norm_num at hle
  exact hle

theorem exists_selected_certificate_strict_zeroOne_card_four_of_integralizable_reductions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk : 2 ≤ k)
    (hV : Fintype.card V = 4)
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
              TypeIntegralizable (removeCandidateInstance inst hk cstar))
    (hsize : ¬ availableTypeCount inst - 1 ≤ k) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  by_contra hno_cert
  have hcount_le_voters :=
    availableTypeCount_le_card_voters_of_strict_zeroOne_of_integralizable_boundary
      inst u x hxfeas hxu hone hunonneg hk hxstrict hzero_step hone_step hno_cert
  have hforced := residual_card_four_bounds inst hk hV hcount_le_voters hsize
  rcases hforced with ⟨hk2, hcount4⟩
  have hanti : AvailableTypesAntichain inst :=
    availableTypes_antichain_of_strict_zeroOne_of_integralizable_boundary
      inst u x hxfeas hxu hone hunonneg hk hxstrict hzero_step hone_step hno_cert
  have hno_singletons : ∀ i : V, ({i} : Finset V) ∉ availableTypes inst :=
    no_singleton_availableType_of_residual_of_integralizable_deletions
      inst u x hunonneg hxfeas hxu hone hxstrict hanti hdelete hno_cert
  have hno_universal : (Finset.univ : Finset V) ∉ availableTypes inst :=
    no_universal_availableType_of_residual_of_integralizable_deletions
      inst u x (by omega) hunonneg hxfeas hxu hone hxstrict hanti hdelete hno_cert
  have hdegree_pos : ∀ i : V, 0 < voterTypeDegree inst i :=
    residual_card_four_degree_pos_of_integralizable_deletions
      inst u x hV hunonneg hxfeas hxu hone hxstrict hdelete hcount4 hno_cert
  rcases exists_covering_pair_card_four
      inst hV hone hanti hno_singletons hno_universal hcount4 hdegree_pos with
    ⟨R, S, hR, hS, hcover⟩
  have hu_one : ∀ i : V, u i ≤ 1 :=
    residual_card_four_utility_le_one_of_integralizable_deletions
      inst u x hV hunonneg hxfeas hxu hone hxstrict hdelete hanti hk2 hcount4 hno_cert
  exact hno_cert
    (exists_selected_certificate_of_two_cover inst u R S (by omega) hR hS hcover hu_one)

end ABCVoting.Existence.CoreFewVoters
