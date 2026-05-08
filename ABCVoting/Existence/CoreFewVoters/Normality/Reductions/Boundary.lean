import ABCVoting.Existence.CoreFewVoters.Normality.Reductions.Common

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

noncomputable def incidenceVector (R : Finset V) : V → ℝ :=
  fun i => if i ∈ R then 1 else 0

lemma incidenceVector_injective :
    Function.Injective (incidenceVector (V := V)) := by
  intro R S h
  ext i
  have hi := congrFun h i
  by_cases hR : i ∈ R <;> by_cases hS : i ∈ S <;>
    simp [incidenceVector, hR, hS] at hi ⊢

/--
Residual linear-dependence reduction from the paper: after all strict
coordinate reductions have been exhausted, the number of available candidate
types is at most the number of voters.
-/
theorem exists_available_relation_of_card_voters_lt_availableTypeCount
    (inst : ABCInstance V C k)
    (hcount : Fintype.card V < availableTypeCount inst) :
    ∃ γ : Finset V → ℝ,
      (∃ R : Finset V, R ∈ availableTypes inst ∧ γ R ≠ 0) ∧
      (∑ R ∈ availableTypes inst, γ R ≤ 0) ∧
      ∀ i : V, ∑ R ∈ (availableTypes inst).filter fun R => i ∈ R, γ R = 0 := by
  classical
  let t : Finset (V → ℝ) := (availableTypes inst).image (incidenceVector (V := V))
  have htcard : t.card = availableTypeCount inst := by
    simp [t, availableTypeCount, Finset.card_image_of_injective _ incidenceVector_injective]
  have hfin : Module.finrank ℝ (V → ℝ) < t.card := by
    rw [htcard, Module.finrank_fintype_fun_eq_card]
    exact hcount
  rcases Module.exists_nontrivial_relation_of_finrank_lt_card (R := ℝ) (M := V → ℝ) hfin with
    ⟨f, hrel, y, hy, hfy⟩
  let γ0 : Finset V → ℝ := fun R => f (incidenceVector R)
  have hnonzero0 : ∃ R : Finset V, R ∈ availableTypes inst ∧ γ0 R ≠ 0 := by
    rcases Finset.mem_image.mp hy with ⟨R, hR, rfl⟩
    exact ⟨R, hR, hfy⟩
  have hutility0 : ∀ i : V, ∑ R ∈ (availableTypes inst).filter fun R => i ∈ R, γ0 R = 0 := by
    intro i
    have hcoord : (∑ e ∈ t, f e • e) i = 0 := by
      simpa using congrFun hrel i
    have hcoord' : ∑ e ∈ t, f e * e i = 0 := by
      simpa [Pi.smul_apply] using hcoord
    have hsum_image :
        ∑ e ∈ t, f e * e i =
          ∑ R ∈ availableTypes inst, f (incidenceVector R) * incidenceVector R i := by
      dsimp [t]
      rw [Finset.sum_image]
      intro R _ S _ hEq
      exact incidenceVector_injective hEq
    have hsum_all : ∑ R ∈ availableTypes inst, f (incidenceVector R) * incidenceVector R i = 0 := by
      rw [← hsum_image]
      exact hcoord'
    simpa [γ0, incidenceVector, Finset.sum_filter] using hsum_all
  by_cases hsum : ∑ R ∈ availableTypes inst, γ0 R ≤ 0
  · exact ⟨γ0, hnonzero0, hsum, hutility0⟩
  · refine ⟨fun R => - γ0 R, ?_, ?_, ?_⟩
    · rcases hnonzero0 with ⟨R, hR, hγR⟩
      exact ⟨R, hR, neg_ne_zero.mpr hγR⟩
    · have hpos : 0 < ∑ R ∈ availableTypes inst, γ0 R := lt_of_not_ge hsum
      simpa using neg_nonpos.mpr hpos.le
    · intro i
      simpa [hutility0 i]

/-- The coordinate formula for moving along an available-type relation. -/
noncomputable def availableRelationPerturbation
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V)
    (γ : Finset V → ℝ) (ε : ℝ) : TypeFractionalCommittee V :=
  fun R => if R ∈ availableTypes inst then x R + ε * γ R else 0

lemma exists_positive_boundary_step_of_available_relation
    (inst : ABCInstance V C k)
    (x : TypeFractionalCommittee V) (γ : Finset V → ℝ)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hnonzero : ∃ R : Finset V, R ∈ availableTypes inst ∧ γ R ≠ 0) :
    ∃ ε : ℝ,
      0 < ε ∧
      (∀ R : Finset V, R ∈ availableTypes inst →
        0 ≤ x R + ε * γ R ∧ x R + ε * γ R ≤ 1) ∧
      ∃ R : Finset V, R ∈ availableTypes inst ∧
        (x R + ε * γ R = 0 ∨ 1 ≤ x R + ε * γ R) := by
  -- Choose the minimum positive step among the finite lower- and upper-bound
  -- constraints `x R / -γ R` and `(1 - x R) / γ R`.
  classical
  let lower : Finset (Finset V) := (availableTypes inst).filter fun R => γ R < 0
  let upper : Finset (Finset V) := (availableTypes inst).filter fun R => 0 < γ R
  let steps : Finset ℝ :=
    lower.image (fun R => x R / (-γ R)) ∪ upper.image (fun R => (1 - x R) / γ R)
  have hsteps_nonempty : steps.Nonempty := by
    rcases hnonzero with ⟨R, hR, hγR⟩
    by_cases hγneg : γ R < 0
    · refine ⟨x R / (-γ R), ?_⟩
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨R, by simp [lower, hR, hγneg], rfl⟩
    · have hγpos : 0 < γ R := lt_of_le_of_ne (not_lt.mp hγneg) (Ne.symm hγR)
      refine ⟨(1 - x R) / γ R, ?_⟩
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨R, by simp [upper, hR, hγpos], rfl⟩
  have hstep_pos : ∀ a ∈ steps, 0 < a := by
    intro a ha
    dsimp [steps] at ha
    rcases Finset.mem_union.mp ha with ha_lower | ha_upper
    · rcases Finset.mem_image.mp ha_lower with ⟨R, hRlower, rfl⟩
      have hRlower_mem : R ∈ (availableTypes inst).filter (fun R => γ R < 0) := by
        simpa [lower] using hRlower
      have hRavail : R ∈ availableTypes inst := (Finset.mem_filter.mp hRlower_mem).1
      have hγneg : γ R < 0 := (Finset.mem_filter.mp hRlower_mem).2
      exact div_pos (hxstrict R hRavail).1 (neg_pos.mpr hγneg)
    · rcases Finset.mem_image.mp ha_upper with ⟨R, hRupper, rfl⟩
      have hRupper_mem : R ∈ (availableTypes inst).filter (fun R => 0 < γ R) := by
        simpa [upper] using hRupper
      have hRavail : R ∈ availableTypes inst := (Finset.mem_filter.mp hRupper_mem).1
      have hγpos : 0 < γ R := (Finset.mem_filter.mp hRupper_mem).2
      exact div_pos (sub_pos.mpr (hxstrict R hRavail).2) hγpos
  let ε : ℝ := steps.min' hsteps_nonempty
  have hεpos : 0 < ε := hstep_pos ε (Finset.min'_mem steps hsteps_nonempty)
  refine ⟨ε, hεpos, ?_, ?_⟩
  · intro R hR
    by_cases hγneg : γ R < 0
    · have hmem : x R / (-γ R) ∈ steps := by
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨R, by simp [lower, hR, hγneg], rfl⟩
      have hεle : ε ≤ x R / (-γ R) := Finset.min'_le steps (x R / (-γ R)) hmem
      have hdenpos : 0 < -γ R := neg_pos.mpr hγneg
      have hmul := mul_le_mul_of_nonneg_right hεle hdenpos.le
      have hcancel : x R / (-γ R) * (-γ R) = x R :=
        div_mul_cancel₀ (x R) (ne_of_gt hdenpos)
      have hlower : 0 ≤ x R + ε * γ R := by nlinarith
      have hupper : x R + ε * γ R ≤ 1 := by
        have hxlt := (hxstrict R hR).2
        have hprod_nonpos : ε * γ R ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hεpos.le hγneg.le
        nlinarith
      exact ⟨hlower, hupper⟩
    · by_cases hγpos : 0 < γ R
      · have hmem : (1 - x R) / γ R ∈ steps := by
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨R, by simp [upper, hR, hγpos], rfl⟩
        have hεle : ε ≤ (1 - x R) / γ R :=
          Finset.min'_le steps ((1 - x R) / γ R) hmem
        have hmul := mul_le_mul_of_nonneg_right hεle hγpos.le
        have hcancel : (1 - x R) / γ R * γ R = 1 - x R :=
          div_mul_cancel₀ (1 - x R) (ne_of_gt hγpos)
        have hlower : 0 ≤ x R + ε * γ R := by
          have hxpos := (hxstrict R hR).1
          have hprod_nonneg : 0 ≤ ε * γ R := mul_nonneg hεpos.le hγpos.le
          nlinarith
        have hupper : x R + ε * γ R ≤ 1 := by nlinarith
        exact ⟨hlower, hupper⟩
      · have hγzero : γ R = 0 := by
          have hnonneg : 0 ≤ γ R := not_lt.mp hγneg
          have hnonpos : γ R ≤ 0 := not_lt.mp hγpos
          linarith
        have hx := hxstrict R hR
        constructor <;> nlinarith
  · have hεmem : ε ∈ steps := Finset.min'_mem steps hsteps_nonempty
    dsimp [steps] at hεmem
    rcases Finset.mem_union.mp hεmem with hmem_lower | hmem_upper
    · rcases Finset.mem_image.mp hmem_lower with ⟨R, hRlower, hReq⟩
      have hRlower_mem : R ∈ (availableTypes inst).filter (fun R => γ R < 0) := by
        simpa [lower] using hRlower
      have hRavail : R ∈ availableTypes inst := (Finset.mem_filter.mp hRlower_mem).1
      have hγneg : γ R < 0 := (Finset.mem_filter.mp hRlower_mem).2
      refine ⟨R, hRavail, Or.inl ?_⟩
      have hdenpos : 0 < -γ R := neg_pos.mpr hγneg
      have hcancel : x R / (-γ R) * (-γ R) = x R :=
        div_mul_cancel₀ (x R) (ne_of_gt hdenpos)
      nlinarith
    · rcases Finset.mem_image.mp hmem_upper with ⟨R, hRupper, hReq⟩
      have hRupper_mem : R ∈ (availableTypes inst).filter (fun R => 0 < γ R) := by
        simpa [upper] using hRupper
      have hRavail : R ∈ availableTypes inst := (Finset.mem_filter.mp hRupper_mem).1
      have hγpos : 0 < γ R := (Finset.mem_filter.mp hRupper_mem).2
      refine ⟨R, hRavail, Or.inr ?_⟩
      have hcancel : (1 - x R) / γ R * γ R = 1 - x R :=
        div_mul_cancel₀ (1 - x R) (ne_of_gt hγpos)
      nlinarith

lemma availableRelationPerturbation_feasible
    (inst : ABCInstance V C k)
    (x : TypeFractionalCommittee V) (γ : Finset V → ℝ) (ε : ℝ)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hcoord : ∀ R : Finset V, R ∈ availableTypes inst →
      0 ≤ x R + ε * γ R ∧ x R + ε * γ R ≤ 1)
    (hsum_nonpos : ∑ R ∈ availableTypes inst, γ R ≤ 0)
    (hε : 0 ≤ ε) :
    IsTypeFractionalFeasibleTotal inst
      (availableRelationPerturbation inst x γ ε) := by
  -- The coordinate bounds handle available types, unavailable types are zero,
  -- and the total sum is bounded by `sum x + ε * sum γ ≤ k`.
  constructor
  · intro R
    by_cases hR : R ∈ availableTypes inst
    · have hsupply_pos : 0 < supply inst R := (mem_availableTypes_iff inst R).mp hR
      have hsupply_one : (1 : ℝ) ≤ (supply inst R : ℝ) := by exact_mod_cast hsupply_pos
      exact
        ⟨by simpa [availableRelationPerturbation, hR] using (hcoord R hR).1,
          by
            simpa [availableRelationPerturbation, hR] using
              le_trans (hcoord R hR).2 hsupply_one⟩
    · have hsupply0 : supply inst R = 0 := by
        have hnotpos : ¬ 0 < supply inst R := by simpa using hR
        exact Nat.eq_zero_of_not_pos hnotpos
      exact
        ⟨by simp [availableRelationPerturbation, hR],
          by simp [availableRelationPerturbation, hR, hsupply0]⟩
  · have hsum_univ :
        (∑ R : Finset V, availableRelationPerturbation inst x γ ε R) =
          ∑ R ∈ availableTypes inst, (x R + ε * γ R) := by
      unfold availableRelationPerturbation
      rw [← Finset.sum_filter]
      have hfilter :
          (Finset.univ.filter fun R : Finset V => R ∈ availableTypes inst) =
            availableTypes inst := by
        ext R
        simp
      rw [hfilter]
    rw [hsum_univ, Finset.sum_add_distrib]
    have hmul :
        (∑ R ∈ availableTypes inst, ε * γ R) =
          ε * (∑ R ∈ availableTypes inst, γ R) := by
      exact (Finset.mul_sum (availableTypes inst) (fun R => γ R) ε).symm
    rw [hmul]
    have hpert_nonpos :
        ε * (∑ R ∈ availableTypes inst, γ R) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε hsum_nonpos
    have hxsum_eq := sum_typeFractional_eq_sum_availableTypes inst x hxfeas
    linarith [hxfeas.2, hpert_nonpos]

lemma availableRelationPerturbation_preserves_utility
    (inst : ABCInstance V C k)
    (x : TypeFractionalCommittee V) (γ : Finset V → ℝ) (ε : ℝ)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hutility_zero :
      ∀ i : V, ∑ R ∈ (availableTypes inst).filter fun R => i ∈ R, γ R = 0) :
    ∀ i : V,
      typeFractionalUtility (availableRelationPerturbation inst x γ ε) i =
        typeFractionalUtility x i := by
  -- Rewrite both utilities as sums over available types containing `i`; the
  -- perturbation contribution is `ε` times the supplied zero relation.
  intro i
  have hy_sum :
      typeFractionalUtility (availableRelationPerturbation inst x γ ε) i =
        ∑ R ∈ (availableTypes inst).filter fun R => i ∈ R, (x R + ε * γ R) := by
    unfold typeFractionalUtility availableRelationPerturbation
    rw [← Finset.sum_filter (s := (Finset.univ : Finset (Finset V)))
      (p := fun R : Finset V => i ∈ R)
      (f := fun R : Finset V => if R ∈ availableTypes inst then x R + ε * γ R else 0)]
    rw [← Finset.sum_filter (s := (Finset.univ.filter fun R : Finset V => i ∈ R))
      (p := fun R : Finset V => R ∈ availableTypes inst)
      (f := fun R : Finset V => x R + ε * γ R)]
    have hfilter :
        ((Finset.univ.filter fun R : Finset V => i ∈ R).filter
            fun R => R ∈ availableTypes inst) =
          (availableTypes inst).filter fun R => i ∈ R := by
      ext R
      simp [and_comm]
    rw [hfilter]
  rw [hy_sum, Finset.sum_add_distrib]
  have hmul :
      (∑ R ∈ (availableTypes inst).filter (fun R => i ∈ R), ε * γ R) =
        ε * (∑ R ∈ (availableTypes inst).filter (fun R => i ∈ R), γ R) := by
    exact
      (Finset.mul_sum ((availableTypes inst).filter (fun R => i ∈ R))
        (fun R => γ R) ε).symm
  rw [hmul, hutility_zero i, mul_zero, add_zero]
  exact (typeFractionalUtility_eq_sum_availableTypes_filter inst x i hxfeas).symm

lemma availableRelationPerturbation_has_boundary
    (inst : ABCInstance V C k)
    (x : TypeFractionalCommittee V) (γ : Finset V → ℝ) (ε : ℝ)
    (hboundary : ∃ R : Finset V, R ∈ availableTypes inst ∧
      (x R + ε * γ R = 0 ∨ 1 ≤ x R + ε * γ R)) :
    ∃ R : Finset V, R ∈ availableTypes inst ∧
      (availableRelationPerturbation inst x γ ε R = 0 ∨
        1 ≤ availableRelationPerturbation inst x γ ε R) := by
  rcases hboundary with ⟨R, hR, hRboundary⟩
  refine ⟨R, hR, ?_⟩
  simpa [availableRelationPerturbation, hR] using hRboundary

theorem exists_nonstrict_witness_of_available_relation
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V) (γ : Finset V → ℝ)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hnonzero : ∃ R : Finset V, R ∈ availableTypes inst ∧ γ R ≠ 0)
    (hsum_nonpos : ∑ R ∈ availableTypes inst, γ R ≤ 0)
    (hutility_zero :
      ∀ i : V, ∑ R ∈ (availableTypes inst).filter fun R => i ∈ R, γ R = 0) :
    ∃ y : TypeFractionalCommittee V,
      IsTypeFractionalFeasibleTotal inst y ∧
      (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i) ∧
      ∃ R : Finset V, R ∈ availableTypes inst ∧ (y R = 0 ∨ 1 ≤ y R) := by
  rcases exists_positive_boundary_step_of_available_relation inst x γ hxstrict hnonzero with
    ⟨ε, hεpos, hcoord, hboundary⟩
  let y := availableRelationPerturbation inst x γ ε
  refine ⟨y, ?_, ?_, ?_⟩
  · exact availableRelationPerturbation_feasible inst x γ ε hxfeas hcoord hsum_nonpos hεpos.le
  · intro i
    rw [availableRelationPerturbation_preserves_utility inst x γ ε hxfeas hutility_zero i]
    exact hxu i
  · exact availableRelationPerturbation_has_boundary inst x γ ε hboundary

theorem selected_certificate_of_zero_boundary_witness_of_integralizable_delete
    (inst : ABCInstance V C k) (u : V → ℤ)
    (y : TypeFractionalCommittee V)
    (hyfeas : IsTypeFractionalFeasibleTotal inst y)
    (hyu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i)
    (Rstar : Finset V)
    (hyRstar : y Rstar = 0)
    (hone : IsZeroOneSupply inst)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (cstar : C)
    (hcstar : candidateType inst cstar = Rstar)
    (hkcard : k ≤ Fintype.card C - 1)
    (hint : TypeIntegralizable (deleteCandidateInstance inst cstar hkcard)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  have hint_inst : TypeIntegrallyFeasibleUtility inst u := by
    exact typeIntegrallyFeasible_of_deleteCandidate_integralizable_zero_weight
      inst u cstar hkcard y hyfeas hyu (by simpa [hcstar] using hyRstar) hunonneg hint
  exact exists_selected_certificate_of_typeIntegrallyFeasible_zeroOne inst u hone hint_inst

theorem selected_certificate_of_one_boundary_witness_of_integralizable_remove
    (inst : ABCInstance V C k) (u : V → ℤ)
    (y : TypeFractionalCommittee V)
    (hyfeas : IsTypeFractionalFeasibleTotal inst y)
    (hyu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i)
    (Rstar : Finset V)
    (hyRstar : 1 ≤ y Rstar)
    (hone : IsZeroOneSupply inst)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (cstar : C)
    (hcstar : candidateType inst cstar = Rstar)
    (hk : 2 ≤ k)
    (hint : TypeIntegralizable (removeCandidateInstance inst hk cstar)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  have hint_inst : TypeIntegrallyFeasibleUtility inst u := by
    exact typeIntegrallyFeasible_of_removeCandidate_integralizable_deleteTypeUtility
      inst u cstar hk y hyfeas hyu (by simpa [hcstar] using hyRstar) hunonneg hint
  exact exists_selected_certificate_of_typeIntegrallyFeasible_zeroOne inst u hone hint_inst

theorem selected_certificate_of_nonstrict_witness_of_integralizable_boundary
    (inst : ABCInstance V C k) (u : V → ℤ)
    (y : TypeFractionalCommittee V)
    (hyfeas : IsTypeFractionalFeasibleTotal inst y)
    (hyu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i)
    (hone : IsZeroOneSupply inst)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hk : 2 ≤ k)
    (hzero_step :
      ∀ Rstar : Finset V, Rstar ∈ availableTypes inst → y Rstar = 0 →
        ∃ cstar : C, ∃ hkcard : k ≤ Fintype.card C - 1,
          candidateType inst cstar = Rstar ∧
            TypeIntegralizable (deleteCandidateInstance inst cstar hkcard))
    (hone_step :
      ∀ Rstar : Finset V, Rstar ∈ availableTypes inst → 1 ≤ y Rstar →
        ∃ cstar : C,
          candidateType inst cstar = Rstar ∧
            TypeIntegralizable (removeCandidateInstance inst hk cstar))
    (hnonstrict :
      ∃ R : Finset V, R ∈ availableTypes inst ∧ (y R = 0 ∨ 1 ≤ y R)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  rcases hnonstrict with ⟨Rstar, hRstar, hboundary⟩
  rcases hboundary with hzero | honeR
  · rcases hzero_step Rstar hRstar hzero with ⟨cstar, hkcard, hcstar, hint⟩
    exact selected_certificate_of_zero_boundary_witness_of_integralizable_delete
      inst u y hyfeas hyu Rstar hzero hone hunonneg cstar hcstar hkcard hint
  · rcases hone_step Rstar hRstar honeR with ⟨cstar, hcstar, hint⟩
    exact selected_certificate_of_one_boundary_witness_of_integralizable_remove
      inst u y hyfeas hyu Rstar honeR hone hunonneg cstar hcstar hk hint

end ABCVoting.Existence.CoreFewVoters
