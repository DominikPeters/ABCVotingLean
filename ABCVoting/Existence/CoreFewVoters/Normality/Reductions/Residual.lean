import ABCVoting.Existence.CoreFewVoters.Normality.Reductions.Strict

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

theorem selected_certificate_lift_zero_utility_deleteVoterInstance
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hone : IsZeroOneSupply inst)
    (i0 : V)
    (hui0 : u i0 = 0)
    (hdel : TypeIntegrallyFeasibleUtility
      (deleteVoterInstance inst i0) (fun i : {i : V // i ≠ i0} => u i.1)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  rcases hdel with ⟨z, hzcap, hzsize, hzu⟩
  rcases exists_committee_of_type_counts (deleteVoterInstance inst i0) z hzcap with
    ⟨W, hWsub, hW_counts⟩
  refine exists_selected_certificate_of_candidate_committee_zeroOne inst u hone W ?_ ?_
  · have hWcard :
        W.card = typeCommitteeSize z :=
      card_eq_typeCommitteeSize_of_type_counts
        (deleteVoterInstance inst i0) z W hW_counts
    rw [hWcard]
    exact hzsize
  · intro i
    by_cases hii0 : i = i0
    · subst i
      rw [hui0]
      exact_mod_cast Nat.zero_le ((W.filter fun c => i0 ∈ candidateType inst c).card)
    · let i' : {i : V // i ≠ i0} := ⟨i, hii0⟩
      have hfilter :
          (W.filter fun c => i ∈ candidateType inst c) =
            (W.filter fun c => i' ∈ candidateType (deleteVoterInstance inst i0) c) := by
        ext c
        simp [i', candidateType_deleteVoterInstance]
      have hcard :
          (W.filter fun c => i' ∈ candidateType (deleteVoterInstance inst i0) c).card =
            typeCommitteeUtility z i' :=
        card_filter_candidateType_mem_eq_typeCommitteeUtility
          (deleteVoterInstance inst i0) z W hW_counts i'
      rw [hfilter, hcard]
      exact hzu i'

theorem selected_certificate_of_zero_utility_voter_deletion_of_integralizable
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (i0 : V)
    (hui0 : u i0 = 0)
    (hint : TypeIntegralizable (deleteVoterInstance inst i0)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  have hfrac_del :
      TypeFractionallyFeasibleUtility
        (deleteVoterInstance inst i0) (fun i : {i : V // i ≠ i0} => u i.1) :=
    typeFractionallyFeasible_deleteVoterInstance inst u x i0 hxfeas hxu
  have hnonneg_del : ∀ i : {i : V // i ≠ i0}, 0 ≤ u i.1 := by
    intro i
    exact hunonneg i.1
  have hdel :
      TypeIntegrallyFeasibleUtility
        (deleteVoterInstance inst i0) (fun i : {i : V // i ≠ i0} => u i.1) :=
    hint (fun i : {i : V // i ≠ i0} => u i.1) hnonneg_del hfrac_del
  exact selected_certificate_lift_zero_utility_deleteVoterInstance inst u hone i0 hui0 hdel

theorem residual_utility_lower_bound_one_of_integralizable_deletions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hdelete :
      ∀ i0 : V, u i0 = 0 → TypeIntegralizable (deleteVoterInstance inst i0))
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ i : V, 1 ≤ u i := by
  intro i
  by_contra hnot
  have hui0 : u i = 0 := by
    have hui_nonneg := hunonneg i
    omega
  exact hno_cert
    (selected_certificate_of_zero_utility_voter_deletion_of_integralizable
      inst u x hunonneg hxfeas hxu hone i hui0 (hdelete i hui0))

theorem selected_certificate_lift_universal_deleteVoterInstance
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hone : IsZeroOneSupply inst)
    (i0 : V)
    (hall : ∀ R : Finset V, R ∈ availableTypes inst → i0 ∈ R)
    (z : TypeCommittee {i : V // i ≠ i0})
    (hzcap : typeCommitteeWithinSupply (deleteVoterInstance inst i0) z)
    (hzsize : typeCommitteeSize z ≤ k)
    (hzu : ∀ i : {i : V // i ≠ i0},
      u i.1 ≤ (typeCommitteeUtility z i : ℤ))
    (hi0size : u i0 ≤ (typeCommitteeSize z : ℤ)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  rcases exists_committee_of_type_counts (deleteVoterInstance inst i0) z hzcap with
    ⟨W, hWsub, hW_counts⟩
  refine exists_selected_certificate_of_candidate_committee_zeroOne inst u hone W ?_ ?_
  · have hWcard :
        W.card = typeCommitteeSize z :=
      card_eq_typeCommitteeSize_of_type_counts
        (deleteVoterInstance inst i0) z W hW_counts
    rw [hWcard]
    exact hzsize
  · intro i
    by_cases hii0 : i = i0
    · subst i
      have hfilter_all :
          (W.filter fun c => i0 ∈ candidateType inst c) = W := by
        ext c
        constructor
        · intro hc
          exact (Finset.mem_filter.mp hc).1
        · intro hcW
          have hcavail : candidateType inst c ∈ availableTypes inst := by
            rw [mem_availableTypes_iff]
            unfold supply candidatesOfType
            have hmem :
                c ∈ (Finset.univ.filter fun d : C =>
                  candidateType inst d = candidateType inst c) := by
              simp
            exact Finset.card_pos.mpr ⟨c, hmem⟩
          exact Finset.mem_filter.mpr ⟨hcW, hall (candidateType inst c) hcavail⟩
      have hWcard :
          W.card = typeCommitteeSize z :=
        card_eq_typeCommitteeSize_of_type_counts
          (deleteVoterInstance inst i0) z W hW_counts
      rw [hfilter_all, hWcard]
      exact hi0size
    · let i' : {i : V // i ≠ i0} := ⟨i, hii0⟩
      have hfilter :
          (W.filter fun c => i ∈ candidateType inst c) =
            (W.filter fun c => i' ∈ candidateType (deleteVoterInstance inst i0) c) := by
        ext c
        simp [i', candidateType_deleteVoterInstance]
      have hcard :
          (W.filter fun c => i' ∈ candidateType (deleteVoterInstance inst i0) c).card =
            typeCommitteeUtility z i' :=
        card_filter_candidateType_mem_eq_typeCommitteeUtility
          (deleteVoterInstance inst i0) z W hW_counts i'
      rw [hfilter, hcard]
      exact hzu i'

theorem selected_certificate_of_universal_voter_deletion_of_integralizable
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (i0 : V)
    (hall : ∀ R : Finset V, R ∈ availableTypes inst → i0 ∈ R)
    (hcover :
      ∀ z : TypeCommittee {i : V // i ≠ i0},
        typeCommitteeWithinSupply (deleteVoterInstance inst i0) z →
        typeCommitteeSize z ≤ k →
        (∀ i : {i : V // i ≠ i0}, u i.1 ≤ (typeCommitteeUtility z i : ℤ)) →
        u i0 ≤ (typeCommitteeSize z : ℤ))
    (hint : TypeIntegralizable (deleteVoterInstance inst i0)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  have hfrac_del :
      TypeFractionallyFeasibleUtility
        (deleteVoterInstance inst i0) (fun i : {i : V // i ≠ i0} => u i.1) :=
    typeFractionallyFeasible_deleteVoterInstance inst u x i0 hxfeas hxu
  have hnonneg_del : ∀ i : {i : V // i ≠ i0}, 0 ≤ u i.1 := by
    intro i
    exact hunonneg i.1
  have hdel :
      TypeIntegrallyFeasibleUtility
        (deleteVoterInstance inst i0) (fun i : {i : V // i ≠ i0} => u i.1) :=
    hint (fun i : {i : V // i ≠ i0} => u i.1) hnonneg_del hfrac_del
  rcases hdel with ⟨z, hzcap, hzsize, hzu⟩
  have hi0size : u i0 ≤ (typeCommitteeSize z : ℤ) :=
    hcover z hzcap hzsize hzu
  exact selected_certificate_lift_universal_deleteVoterInstance
    inst u hone i0 hall z hzcap hzsize hzu hi0size

theorem residual_utility_upper_bound_k_sub_one_of_missing_type
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hmissing : ∀ i : V, ∃ R : Finset V, R ∈ availableTypes inst ∧ i ∉ R) :
    ∀ i : V, u i ≤ ((k - 1 : ℕ) : ℤ) := by
  intro i
  rcases hmissing i with ⟨R, hR, hiR⟩
  have hutil_add_le :=
    typeFractionalUtility_add_weight_le_total_of_not_mem x i R (fun S => (hxfeas.1 S).1) hiR
  have htotal_le : ∑ S : Finset V, x S ≤ (k : ℝ) := hxfeas.2
  have hxRpos : 0 < x R := (hxstrict R hR).1
  have hutil_lt_k : typeFractionalUtility x i < (k : ℝ) := by
    linarith
  have hui_lt : (u i : ℝ) < (k : ℝ) := lt_of_le_of_lt (hxu i) hutil_lt_k
  have hui_lt_int : u i < (k : ℤ) := by
    exact_mod_cast hui_lt
  have hsub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by
    have hkpos := inst.k_pos
    omega
  rw [← hsub]
  omega

theorem no_singleton_availableType_of_residual_of_integralizable_deletions
    (inst : ABCInstance V C k) (u : V → ℤ) (x : TypeFractionalCommittee V)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hanti : AvailableTypesAntichain inst)
    (hdelete :
      ∀ i0 : V, u i0 = 0 → TypeIntegralizable (deleteVoterInstance inst i0))
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ i : V, ({i} : Finset V) ∉ availableTypes inst := by
  intro i hsing
  have hge_one :=
    residual_utility_lower_bound_one_of_integralizable_deletions
      inst u x hunonneg hxfeas hxu hone hdelete hno_cert i
  have hutil_eq : typeFractionalUtility x i = x ({i} : Finset V) := by
    unfold typeFractionalUtility
    rw [Finset.sum_eq_single ({i} : Finset V)]
    · simp
    · intro R _hR hRne
      by_cases hiR : i ∈ R
      · by_cases hAvail : R ∈ availableTypes inst
        · have hsub : ({i} : Finset V) ⊆ R := by
            intro j hj
            have hji : j = i := by simpa using hj
            simpa [hji] using hiR
          have hEq : ({i} : Finset V) = R := hanti hsing hAvail hsub
          exact False.elim (hRne hEq.symm)
        · have hxR0 := typeFractional_eq_zero_of_not_available inst x R hxfeas hAvail
          simp [hiR, hxR0]
      · simp [hiR]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hlt : typeFractionalUtility x i < 1 := by
    rw [hutil_eq]
    exact (hxstrict ({i} : Finset V) hsing).2
  have hge_real : (1 : ℝ) ≤ typeFractionalUtility x i :=
    le_trans (by exact_mod_cast hge_one) (hxu i)
  linarith

theorem no_universal_availableType_of_residual_of_integralizable_deletions
    (inst : ABCInstance V C k) (u : V → ℤ) (x : TypeFractionalCommittee V)
    (hVpos : 0 < Fintype.card V)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hanti : AvailableTypesAntichain inst)
    (hdelete :
      ∀ i0 : V, u i0 = 0 → TypeIntegralizable (deleteVoterInstance inst i0))
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    (Finset.univ : Finset V) ∉ availableTypes inst := by
  intro huniv
  have huniv_card : 0 < (Finset.univ : Finset V).card := by
    simpa using hVpos
  rcases Finset.card_pos.mp huniv_card with ⟨i, _hi⟩
  have hge_one :=
    residual_utility_lower_bound_one_of_integralizable_deletions
      inst u x hunonneg hxfeas hxu hone hdelete hno_cert i
  have hutil_eq : typeFractionalUtility x i = x (Finset.univ : Finset V) := by
    unfold typeFractionalUtility
    rw [Finset.sum_eq_single (Finset.univ : Finset V)]
    · simp
    · intro R _hR hRne
      by_cases hAvail : R ∈ availableTypes inst
      · have hEq : R = (Finset.univ : Finset V) := hanti hAvail huniv (by intro j _; simp)
        exact False.elim (hRne hEq)
      · have hxR0 := typeFractional_eq_zero_of_not_available inst x R hxfeas hAvail
        by_cases hiR : i ∈ R <;> simp [hiR, hxR0]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hlt : typeFractionalUtility x i < 1 := by
    rw [hutil_eq]
    exact (hxstrict (Finset.univ : Finset V) huniv).2
  have hge_real : (1 : ℝ) ≤ typeFractionalUtility x i :=
    le_trans (by exact_mod_cast hge_one) (hxu i)
  linarith

theorem exists_selected_certificate_strict_zeroOne_card_le_three_of_integralizable_reductions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk : 2 ≤ k)
    (hV : Fintype.card V ≤ 3)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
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
  have hcount_gt : k + 1 < availableTypeCount inst := by
    omega
  omega

end ABCVoting.Existence.CoreFewVoters
