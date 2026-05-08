import ABCVoting.Existence.CoreFewVoters.Normality.Reductions.Boundary

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

theorem strict_witness_contradicts_available_relation_of_integralizable_boundary
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V) (γ : Finset V → ℝ)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hk : 2 ≤ k)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hnonzero : ∃ R : Finset V, R ∈ availableTypes inst ∧ γ R ≠ 0)
    (hsum_nonpos : ∑ R ∈ availableTypes inst, γ R ≤ 0)
    (hutility_zero :
      ∀ i : V, ∑ R ∈ (availableTypes inst).filter fun R => i ∈ R, γ R = 0)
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
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    False := by
  rcases exists_nonstrict_witness_of_available_relation inst u x γ
      hxfeas hxu hxstrict hnonzero hsum_nonpos hutility_zero with
    ⟨y, hyfeas, hyu, hnonstrict⟩
  exact hno_cert
    (selected_certificate_of_nonstrict_witness_of_integralizable_boundary
      inst u y hyfeas hyu hone hunonneg hk
      (fun Rstar hRstar hyRstar =>
        hzero_step y Rstar hyfeas hyu hRstar hyRstar)
      (fun Rstar hRstar hyRstar =>
        hone_step y Rstar hyfeas hyu hRstar hyRstar)
      hnonstrict)

theorem exists_nonstrict_witness_of_comparable_availableTypes
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    {R S : Finset V}
    (hR : R ∈ availableTypes inst) (hS : S ∈ availableTypes inst)
    (hsub : R ⊆ S) (hne : R ≠ S) :
    ∃ y : TypeFractionalCommittee V,
      IsTypeFractionalFeasibleTotal inst y ∧
      (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i) ∧
      ∃ T : Finset V, T ∈ availableTypes inst ∧ (y T = 0 ∨ 1 ≤ y T) := by
  let δ : ℝ := min (x R) (1 - x S)
  let y : TypeFractionalCommittee V :=
    fun T => if T = R then x R - δ else if T = S then x S + δ else x T
  have hSR : S ≠ R := fun h => hne h.symm
  have hδpos : 0 < δ := by
    have hxRpos := (hxstrict R hR).1
    have hxSlt := (hxstrict S hS).2
    simp [δ]
    constructor <;> linarith
  have hδ_le_R : δ ≤ x R := by simp [δ]
  have hδ_le_S : δ ≤ 1 - x S := by simp [δ]
  have hS_mem_erase : S ∈ (Finset.univ.erase R : Finset (Finset V)) := by
    simp [hSR]
  have hy_bounds : ∀ T : Finset V, 0 ≤ y T ∧ y T ≤ supply inst T := by
    intro T
    by_cases hTR : T = R
    · subst T
      constructor
      · simp [y, hδ_le_R]
      · have hxle := (hxfeas.1 R).2
        simp [y]
        linarith
    · by_cases hTS : T = S
      · subst T
        constructor
        · have hxnonneg := (hxfeas.1 S).1
          simp [y, hSR]
          linarith
        · have hsupply_pos : 0 < supply inst S := (mem_availableTypes_iff inst S).mp hS
          have hsupply_one : (1 : ℝ) ≤ (supply inst S : ℝ) := by exact_mod_cast hsupply_pos
          simp [y, hSR]
          linarith
      · simp [y, hTR, hTS, (hxfeas.1 T)]
  have hsum_y : (∑ T : Finset V, y T) = ∑ T : Finset V, x T := by
    have hy_decomp : (∑ T : Finset V, y T) =
        y R + y S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), y T := by
      calc
        (∑ T : Finset V, y T) = y R + ∑ T ∈ (Finset.univ.erase R), y T := by
          exact (Finset.univ.add_sum_erase y (Finset.mem_univ R)).symm
        _ = y R + (y S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), y T) := by
          rw [← Finset.add_sum_erase (Finset.univ.erase R) y hS_mem_erase]
        _ = y R + y S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), y T := by
          ring
    have hx_decomp : (∑ T : Finset V, x T) =
        x R + x S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), x T := by
      calc
        (∑ T : Finset V, x T) = x R + ∑ T ∈ (Finset.univ.erase R), x T := by
          exact (Finset.univ.add_sum_erase x (Finset.mem_univ R)).symm
        _ = x R + (x S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), x T) := by
          rw [← Finset.add_sum_erase (Finset.univ.erase R) x hS_mem_erase]
        _ = x R + x S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), x T := by
          ring
    rw [hy_decomp, hx_decomp]
    have hsum_rest : (∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), y T) =
        ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), x T := by
      apply Finset.sum_congr rfl
      intro T hT
      have hTR : T ≠ R := by
        have hTmem : T ∈ (Finset.univ.erase R : Finset (Finset V)) :=
          Finset.mem_of_mem_erase hT
        exact (Finset.mem_erase.mp hTmem).1
      have hTS : T ≠ S := (Finset.mem_erase.mp hT).1
      simp [y, hTR, hTS]
    rw [hsum_rest]
    simp [y, hSR]
  have hyfeas : IsTypeFractionalFeasibleTotal inst y :=
    ⟨hy_bounds, by rw [hsum_y]; exact hxfeas.2⟩
  have hutil_mono : ∀ i : V, typeFractionalUtility x i ≤ typeFractionalUtility y i := by
    intro i
    unfold typeFractionalUtility
    let fx : Finset V → ℝ := fun T => if i ∈ T then x T else 0
    let fy : Finset V → ℝ := fun T => if i ∈ T then y T else 0
    have hrest : (∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), fx T) =
        ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), fy T := by
      apply Finset.sum_congr rfl
      intro T hT
      have hTR : T ≠ R := by
        have hTmem : T ∈ (Finset.univ.erase R : Finset (Finset V)) :=
          Finset.mem_of_mem_erase hT
        exact (Finset.mem_erase.mp hTmem).1
      have hTS : T ≠ S := (Finset.mem_erase.mp hT).1
      simp [fx, fy, y, hTR, hTS]
    have hx_decomp : (∑ T : Finset V, fx T) =
        fx R + fx S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), fx T := by
      calc
        (∑ T : Finset V, fx T) = fx R + ∑ T ∈ (Finset.univ.erase R), fx T := by
          exact (Finset.univ.add_sum_erase fx (Finset.mem_univ R)).symm
        _ = fx R + (fx S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), fx T) := by
          rw [← Finset.add_sum_erase (Finset.univ.erase R) fx hS_mem_erase]
        _ = fx R + fx S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), fx T := by
          ring
    have hy_decomp : (∑ T : Finset V, fy T) =
        fy R + fy S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), fy T := by
      calc
        (∑ T : Finset V, fy T) = fy R + ∑ T ∈ (Finset.univ.erase R), fy T := by
          exact (Finset.univ.add_sum_erase fy (Finset.mem_univ R)).symm
        _ = fy R + (fy S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), fy T) := by
          rw [← Finset.add_sum_erase (Finset.univ.erase R) fy hS_mem_erase]
        _ = fy R + fy S + ∑ T ∈ ((Finset.univ.erase R).erase S : Finset (Finset V)), fy T := by
          ring
    rw [hx_decomp, hy_decomp, hrest]
    by_cases hiR : i ∈ R
    · have hiS : i ∈ S := hsub hiR
      simp [fx, fy, y, hiR, hiS, hSR]
    · by_cases hiS : i ∈ S
      · simp [fx, fy, y, hiR, hiS, hSR]
        linarith [le_of_lt hδpos]
      · simp [fx, fy, y, hiR, hiS, hSR]
  have hyu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i := by
    intro i
    exact le_trans (hxu i) (hutil_mono i)
  have hy_nonstrict : ∃ T : Finset V, T ∈ availableTypes inst ∧ (y T = 0 ∨ 1 ≤ y T) := by
    by_cases hδR : δ = x R
    · refine ⟨R, hR, Or.inl ?_⟩
      simp [y, hδR]
    · refine ⟨S, hS, Or.inr ?_⟩
      have hδS : δ = 1 - x S := by
        unfold δ at hδR ⊢
        exact min_eq_right_iff.mpr (le_of_not_ge (fun h => hδR (min_eq_left h)))
      simp [y, hSR, hδS]
  exact ⟨y, hyfeas, hyu, hy_nonstrict⟩

theorem availableTypeCount_le_card_voters_of_strict_zeroOne_of_integralizable_boundary
    (inst : ABCInstance V C k) (u : V → ℤ) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hk : 2 ≤ k)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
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
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    availableTypeCount inst ≤ Fintype.card V := by
  by_contra hnot
  have hcount : Fintype.card V < availableTypeCount inst := by
    omega
  rcases exists_available_relation_of_card_voters_lt_availableTypeCount inst hcount with
    ⟨γ, hnonzero, hsum_nonpos, hutility_zero⟩
  exact False.elim
    (strict_witness_contradicts_available_relation_of_integralizable_boundary
      inst u x γ hxfeas hxu hone hunonneg hk hxstrict hnonzero hsum_nonpos
      hutility_zero hzero_step hone_step hno_cert)

theorem availableTypes_antichain_of_strict_zeroOne_of_integralizable_boundary
    (inst : ABCInstance V C k) (u : V → ℤ) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hk : 2 ≤ k)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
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
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    AvailableTypesAntichain inst := by
  intro R S hR hS hsub
  by_contra hne
  rcases exists_nonstrict_witness_of_comparable_availableTypes
      inst u x hxfeas hxu hxstrict hR hS hsub hne with
    ⟨y, hyfeas, hyu, hnonstrict⟩
  exact hno_cert
    (selected_certificate_of_nonstrict_witness_of_integralizable_boundary
      inst u y hyfeas hyu hone hunonneg hk
      (fun Rstar hRstar hyRstar =>
        hzero_step y Rstar hyfeas hyu hRstar hyRstar)
      (fun Rstar hRstar hyRstar =>
        hone_step y Rstar hyfeas hyu hRstar hyRstar)
      hnonstrict)

end ABCVoting.Existence.CoreFewVoters
