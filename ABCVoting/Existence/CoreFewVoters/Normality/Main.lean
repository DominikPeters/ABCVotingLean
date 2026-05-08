import ABCVoting.Existence.CoreFewVoters.Normality.FiveKThree

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

lemma residual_k_eq_two_or_three_of_card_five
    (inst : ABCInstance V C k)
    (hk : 2 ≤ k)
    (hV : Fintype.card V = 5)
    (hcount_le_voters : availableTypeCount inst ≤ Fintype.card V)
    (hsize : ¬ availableTypeCount inst - 1 ≤ k) :
    k = 2 ∨ k = 3 := by
  have hgt : k + 1 < availableTypeCount inst := by
    omega
  omega

/--
Finite combinatorial certificate for the residual `n ≤ 5` case: there is a
set `S` of available types of size at most `k` that meets all integral utility
lower bounds.
-/
structure StrictZeroOneReductionData
    (inst : ABCInstance V C k) (u : V → ℤ) (hk : 2 ≤ k) : Prop where
  deleteVoter :
    ∀ i0 : V, u i0 = 0 → TypeIntegralizable (deleteVoterInstance inst i0)
  zeroBoundary :
    ∀ (y : TypeFractionalCommittee V) (Rstar : Finset V),
      IsTypeFractionalFeasibleTotal inst y →
      (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i) →
      Rstar ∈ availableTypes inst → y Rstar = 0 →
        ∃ cstar : C, ∃ hkcard : k ≤ Fintype.card C - 1,
          candidateType inst cstar = Rstar ∧
            TypeIntegralizable (deleteCandidateInstance inst cstar hkcard)
  oneBoundary :
    ∀ (y : TypeFractionalCommittee V) (Rstar : Finset V),
      IsTypeFractionalFeasibleTotal inst y →
      (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i) →
      Rstar ∈ availableTypes inst → 1 ≤ y Rstar →
        ∃ cstar : C,
          candidateType inst cstar = Rstar ∧
            TypeIntegralizable (removeCandidateInstance inst hk cstar)
  lowDegree :
    ∀ i0 : V,
      u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ) →
        ∃ S : Finset (Finset V),
          S ⊆ availableTypes inst ∧
          S.card ≤ k ∧
          ∀ i : V,
            u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)

theorem exists_selected_certificate_strict_zeroOne_five_of_integralizable_reductions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk : 2 ≤ k)
    (hV : Fintype.card V ≤ 5)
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
    (hlow :
      ∀ i0 : V,
        u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ) →
          ∃ S : Finset (Finset V),
            S ⊆ availableTypes inst ∧
            S.card ≤ k ∧
            ∀ i : V,
              u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ))
    (hsize : ¬ availableTypeCount inst - 1 ≤ k) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  by_contra hno_cert
  by_cases hV3 : Fintype.card V ≤ 3
  · exact hno_cert
      (exists_selected_certificate_strict_zeroOne_card_le_three_of_integralizable_reductions
        inst u x hk hV3 hunonneg hxfeas hxu hone hxstrict
        hzero_step hone_step hsize)
  by_cases hV4 : Fintype.card V = 4
  · exact hno_cert
      (exists_selected_certificate_strict_zeroOne_card_four_of_integralizable_reductions
        inst u x hk hV4 hunonneg hxfeas hxu hone hxstrict hdelete
        hzero_step hone_step hsize)
  have hV5 : Fintype.card V = 5 := by
    omega
  by_cases hk2 : k = 2
  · exact hno_cert
      (exists_selected_certificate_strict_zeroOne_card_five_k_two_of_integralizable_reductions
        inst u x hk2 hV5 hunonneg hxfeas hxu hone hxstrict hdelete
        hzero_step
        (fun y Rstar hyfeas hyu hRstar hyRstar => by
          rcases hone_step y Rstar hyfeas hyu hRstar hyRstar with ⟨cstar, hcstar, hint⟩
          refine ⟨cstar, hcstar, ?_⟩
          simpa using hint)
        hsize)
  have hcount_le_voters :=
    availableTypeCount_le_card_voters_of_strict_zeroOne_of_integralizable_boundary
      inst u x hxfeas hxu hone hunonneg hk hxstrict hzero_step hone_step hno_cert
  have hk3 : k = 3 := by
    rcases residual_k_eq_two_or_three_of_card_five
        inst hk hV5 hcount_le_voters hsize with hk2' | hk3'
    · exact False.elim (hk2 hk2')
    · exact hk3'
  exact hno_cert
    (exists_selected_certificate_strict_zeroOne_card_five_k_three_of_integralizable_reductions
      inst u x hk3 hV5 hunonneg hxfeas hxu hone hxstrict hdelete
      hzero_step
      (fun y Rstar hyfeas hyu hRstar hyRstar => by
        rcases hone_step y Rstar hyfeas hyu hRstar hyRstar with ⟨cstar, hcstar, hint⟩
        refine ⟨cstar, hcstar, ?_⟩
        simpa using hint)
      hlow hsize)

theorem exists_selected_certificate_strict_zeroOne_five_of_reductionData
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk : 2 ≤ k)
    (hV : Fintype.card V ≤ 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hred : StrictZeroOneReductionData inst u hk)
    (hsize : ¬ availableTypeCount inst - 1 ≤ k) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  exact exists_selected_certificate_strict_zeroOne_five_of_integralizable_reductions
    inst u x hk hV hunonneg hxfeas hxu hone hxstrict
    hred.deleteVoter hred.zeroBoundary hred.oneBoundary hred.lowDegree hsize

/--
The finite residual case from `papers/corefewvoters.tex`.

All prior reduction lemmas have removed positive integer coordinates, zero
coordinates, repeated candidate types, and large terminal committees. What
remains is exactly the paper's minimal zero-one-supply case.
-/
theorem typeIntegrallyFeasible_of_strict_zeroOne_five_of_integralizable_reductions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk : 2 ≤ k)
    (hV : Fintype.card V ≤ 5)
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
    (hlow :
      ∀ i0 : V,
        u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ) →
          ∃ S : Finset (Finset V),
            S ⊆ availableTypes inst ∧
            S.card ≤ k ∧
            ∀ i : V,
              u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ))
    (hsize : ¬ availableTypeCount inst - 1 ≤ k) :
    TypeIntegrallyFeasibleUtility inst u := by
  by_cases hzero : ∀ i : V, u i = 0
  · exact typeIntegrallyFeasibleUtility_zero inst u hzero
  rcases exists_selected_certificate_strict_zeroOne_five_of_integralizable_reductions
      inst u x hk hV hunonneg hxfeas hxu hone hxstrict hdelete
      hzero_step hone_step hlow hsize with
    ⟨S, hSsub, hSsize, hSu⟩
  exact typeIntegrallyFeasible_of_selected_types inst u S hSsub hSsize hSu

theorem typeIntegrallyFeasible_of_strict_zeroOne_five_of_reductionData
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk : 2 ≤ k)
    (hV : Fintype.card V ≤ 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hred : StrictZeroOneReductionData inst u hk)
    (hsize : ¬ availableTypeCount inst - 1 ≤ k) :
    TypeIntegrallyFeasibleUtility inst u := by
  exact typeIntegrallyFeasible_of_strict_zeroOne_five_of_integralizable_reductions
    inst u x hk hV hunonneg hxfeas hxu hone hxstrict
    hred.deleteVoter hred.zeroBoundary hred.oneBoundary hred.lowDegree hsize

lemma exists_typeFractionallyFeasible_sub_single_of_not_weights_lt_one
    (inst : ABCInstance V C k) (u : V → ℤ) (hk : 2 ≤ k)
    (hnot : ¬ ∀ x : TypeFractionalCommittee V,
      IsTypeFractionalFeasibleTotal inst x →
      (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) →
      ∀ R : Finset V, R ∈ availableTypes inst → x R < 1) :
    ∃ Rstar : Finset V,
      Rstar ∈ availableTypes inst ∧
      TypeFractionallyFeasibleUtility (decrementCommitteeSizeInstance inst hk)
        (fun i => u i - if i ∈ Rstar then 1 else 0) := by
  rcases exists_available_weight_ge_one_of_not_weights_lt_one inst u hnot with
    ⟨x, hxfeas, hxu, Rstar, hRstar, hxRstar⟩
  exact ⟨Rstar, hRstar,
    typeFractionallyFeasible_sub_single_of_weight_ge_one inst u Rstar hk x hxfeas hxu hxRstar⟩

theorem typeIntegralizable_deleteVoterInstance_of_card_voters_le_five_nested
    (inst : ABCInstance V C k)
    (hV : Fintype.card V ≤ 5)
    (i0 : V) :
    TypeIntegralizable (deleteVoterInstance inst i0) := by
  have hlt : Fintype.card {i : V // i ≠ i0} < Fintype.card V :=
    card_deleteVoter_lt i0
  have hcard : Fintype.card {i : V // i ≠ i0} ≤ 4 := by
    omega
  exact typeIntegralizable_of_card_voters_le_four_nested
    (deleteVoterInstance inst i0) hcard

theorem typeIntegralizable_of_card_voters_le_five_aux (m : ℕ) :
    ∀ {k : ℕ} {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C],
      k + Fintype.card C ≤ m →
      (inst : ABCInstance V C k) →
      Fintype.card V ≤ 5 →
      TypeIntegralizable inst := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
  intro k V C _ _ _ _ hmeasure inst hV
  intro u hunonneg hfrac
  by_cases hzero : ∀ i : V, u i = 0
  · exact typeIntegrallyFeasibleUtility_zero inst u hzero
  · have hcountpos : 0 < availableTypeCount inst :=
      exists_availableType_of_nonzero_fractionally_feasible inst u hunonneg hzero hfrac
    by_cases hcount1 : availableTypeCount inst = 1
    · exact typeIntegralizable_of_availableTypeCount_eq_one inst hcount1 u hunonneg hfrac
    by_cases hk1 : k = 1
    · subst k
      exact typeIntegralizable_of_committeeSize_one inst u hunonneg hfrac
    · have hk_ne_zero : k ≠ 0 := Nat.ne_of_gt inst.k_pos
      have hk_ge_two : 2 ≤ k := by
        omega
      have hcount_ge_two : 2 ≤ availableTypeCount inst := by
        omega
      by_cases htotal : (∑ R : Finset V, supply inst R) ≤ k
      · exact typeIntegralizable_of_totalSupply_le_k inst htotal u hunonneg hfrac
      · by_cases hterminal :
            (availableTypeCount inst - 1 ≤ k) ∧
              (∀ x : TypeFractionalCommittee V,
                IsTypeFractionalFeasibleTotal inst x →
                (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) →
                ∀ R : Finset V, R ∈ availableTypes inst → x R < 1)
        · rcases hterminal with ⟨hsize, hxlt⟩
          exact typeIntegrallyFeasible_of_utility_le_degree_sub_one inst u hcountpos hsize
            (utility_le_degree_sub_one_of_weights_lt_one inst u hunonneg hfrac hxlt)
        · by_cases hsize : availableTypeCount inst - 1 ≤ k
          · have hnotlt :
                ¬ ∀ x : TypeFractionalCommittee V,
                  IsTypeFractionalFeasibleTotal inst x →
                  (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) →
                  ∀ R : Finset V, R ∈ availableTypes inst → x R < 1 := by
              intro hxlt
              exact hterminal ⟨hsize, hxlt⟩
            rcases exists_available_weight_ge_one_of_not_weights_lt_one inst u hnotlt with
              ⟨x, hxfeas, hxu, Rstar, hRstar, hxRstar⟩
            rcases exists_candidate_of_availableType inst hRstar with ⟨cstar, hcstar⟩
            refine typeIntegrallyFeasible_of_removeCandidate_integralizable_deleteTypeUtility
              inst u cstar hk_ge_two x hxfeas hxu (by simpa [hcstar] using hxRstar)
              hunonneg ?_
            have hcard :
                Fintype.card {c : C // c ≠ cstar} = Fintype.card C - 1 := by
              rw [Fintype.card_subtype_compl]
              simp
            have hlt :
                (k - 1) + Fintype.card {c : C // c ≠ cstar} < m := by
              rw [hcard]
              omega
            exact ih ((k - 1) + Fintype.card {c : C // c ≠ cstar}) hlt
              (le_rfl : (k - 1) + Fintype.card {c : C // c ≠ cstar} ≤
                (k - 1) + Fintype.card {c : C // c ≠ cstar})
              (removeCandidateInstance inst hk_ge_two cstar) hV
          · rcases hfrac with ⟨x, hxfeas, hxu⟩
            by_cases hbig : ∃ R : Finset V, R ∈ availableTypes inst ∧ 1 ≤ x R
            · rcases hbig with ⟨Rstar, hRstar, hxRstar⟩
              rcases exists_candidate_of_availableType inst hRstar with ⟨cstar, hcstar⟩
              refine typeIntegrallyFeasible_of_removeCandidate_integralizable_deleteTypeUtility
                inst u cstar hk_ge_two x hxfeas hxu (by simpa [hcstar] using hxRstar)
                hunonneg ?_
              have hcard :
                  Fintype.card {c : C // c ≠ cstar} = Fintype.card C - 1 := by
                rw [Fintype.card_subtype_compl]
                simp
              have hlt :
                  (k - 1) + Fintype.card {c : C // c ≠ cstar} < m := by
                rw [hcard]
                omega
              exact ih ((k - 1) + Fintype.card {c : C // c ≠ cstar}) hlt
                (le_rfl : (k - 1) + Fintype.card {c : C // c ≠ cstar} ≤
                  (k - 1) + Fintype.card {c : C // c ≠ cstar})
                (removeCandidateInstance inst hk_ge_two cstar) hV
            · by_cases hzeroAvail :
                ∃ R : Finset V, R ∈ availableTypes inst ∧ x R = 0
              · rcases hzeroAvail with ⟨Rstar, hRstar, hxRstar_zero⟩
                rcases exists_candidate_of_availableType inst hRstar with ⟨cstar, hcstar⟩
                have hkcard : k ≤ Fintype.card C - 1 := by
                  have hsum := sum_supply_eq_card_candidates inst
                  omega
                refine typeIntegrallyFeasible_of_deleteCandidate_integralizable_zero_weight
                  inst u cstar hkcard x hxfeas hxu (by simpa [hcstar] using hxRstar_zero)
                  hunonneg ?_
                have hcard :
                    Fintype.card {c : C // c ≠ cstar} = Fintype.card C - 1 := by
                  rw [Fintype.card_subtype_compl]
                  simp
                have hlt :
                    k + Fintype.card {c : C // c ≠ cstar} < m := by
                  rw [hcard]
                  omega
                exact ih (k + Fintype.card {c : C // c ≠ cstar}) hlt
                  (le_rfl : k + Fintype.card {c : C // c ≠ cstar} ≤
                    k + Fintype.card {c : C // c ≠ cstar})
                  (deleteCandidateInstance inst cstar hkcard) hV
              · by_cases hmulti :
                  ∃ R : Finset V, R ∈ availableTypes inst ∧ 2 ≤ supply inst R
                · rcases hmulti with ⟨Rstar, hRstar, hsupplyRstar⟩
                  rcases exists_candidate_of_availableType inst hRstar with ⟨cstar, hcstar⟩
                  have hxlt : x Rstar < 1 := by
                    have hnot : ¬ 1 ≤ x Rstar := by
                      intro hxge
                      exact hbig ⟨Rstar, hRstar, hxge⟩
                    exact not_le.mp hnot
                  have hkcard : k ≤ Fintype.card C - 1 := by
                    have hsum := sum_supply_eq_card_candidates inst
                    omega
                  refine typeIntegrallyFeasible_of_deleteCandidate_integralizable_weight_lt_one
                    inst u cstar hkcard x hxfeas hxu (by simpa [hcstar] using hxlt)
                    (by simpa [hcstar] using hsupplyRstar) hunonneg ?_
                  have hcard :
                      Fintype.card {c : C // c ≠ cstar} = Fintype.card C - 1 := by
                    rw [Fintype.card_subtype_compl]
                    simp
                  have hlt :
                      k + Fintype.card {c : C // c ≠ cstar} < m := by
                    rw [hcard]
                    omega
                  exact ih (k + Fintype.card {c : C // c ≠ cstar}) hlt
                    (le_rfl : k + Fintype.card {c : C // c ≠ cstar} ≤
                      k + Fintype.card {c : C // c ≠ cstar})
                    (deleteCandidateInstance inst cstar hkcard) hV
                · have hone : IsZeroOneSupply inst := by
                    intro R
                    by_contra hnotle
                    have hsupplyR : 2 ≤ supply inst R := by omega
                    have hR : R ∈ availableTypes inst :=
                      (mem_availableTypes_iff inst R).mpr (by omega)
                    exact hmulti ⟨R, hR, hsupplyR⟩
                  have hxstrict :
                      ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1 :=
                    strict_weight_on_available_of_no_big_no_zero inst x hxfeas hbig hzeroAvail
                  have hcount_eq_total :
                      availableTypeCount inst = ∑ R : Finset V, supply inst R :=
                    availableTypeCount_eq_totalSupply_of_zeroOneSupply inst hone
                  have hcount_gt_k : k < availableTypeCount inst := by
                    omega
                  have hdelete_step :
                      ∀ i0 : V, u i0 = 0 →
                        TypeIntegralizable (deleteVoterInstance inst i0) := by
                    intro i0 hui0
                    exact typeIntegralizable_deleteVoterInstance_of_card_voters_le_five_nested
                      inst hV i0
                  have hzero_step :
                      ∀ (y : TypeFractionalCommittee V) (Rstar : Finset V),
                        IsTypeFractionalFeasibleTotal inst y →
                        (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i) →
                        Rstar ∈ availableTypes inst → y Rstar = 0 →
                          ∃ cstar : C, ∃ hkcard : k ≤ Fintype.card C - 1,
                            candidateType inst cstar = Rstar ∧
                              TypeIntegralizable (deleteCandidateInstance inst cstar hkcard) := by
                    intro y Rstar hyfeas hyu hRstar hyRstar
                    rcases exists_candidate_of_availableType inst hRstar with ⟨cstar, hcstar⟩
                    have hkcard : k ≤ Fintype.card C - 1 := by
                      have hsum := sum_supply_eq_card_candidates inst
                      have hcardC : availableTypeCount inst = Fintype.card C := by
                        rw [hcount_eq_total, hsum]
                      omega
                    refine ⟨cstar, hkcard, hcstar, ?_⟩
                    have hcard :
                        Fintype.card {c : C // c ≠ cstar} = Fintype.card C - 1 := by
                      rw [Fintype.card_subtype_compl]
                      simp
                    have hlt :
                        k + Fintype.card {c : C // c ≠ cstar} < m := by
                      rw [hcard]
                      omega
                    exact ih (k + Fintype.card {c : C // c ≠ cstar}) hlt
                      (le_rfl : k + Fintype.card {c : C // c ≠ cstar} ≤
                        k + Fintype.card {c : C // c ≠ cstar})
                      (deleteCandidateInstance inst cstar hkcard) hV
                  have hone_step :
                      ∀ (y : TypeFractionalCommittee V) (Rstar : Finset V),
                        IsTypeFractionalFeasibleTotal inst y →
                        (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i) →
                        Rstar ∈ availableTypes inst → 1 ≤ y Rstar →
                          ∃ cstar : C,
                            candidateType inst cstar = Rstar ∧
                              TypeIntegralizable (removeCandidateInstance inst hk_ge_two cstar) := by
                    intro y Rstar hyfeas hyu hRstar hyRstar
                    rcases exists_candidate_of_availableType inst hRstar with ⟨cstar, hcstar⟩
                    refine ⟨cstar, hcstar, ?_⟩
                    have hcard :
                        Fintype.card {c : C // c ≠ cstar} = Fintype.card C - 1 := by
                      rw [Fintype.card_subtype_compl]
                      simp
                    have hlt :
                        (k - 1) + Fintype.card {c : C // c ≠ cstar} < m := by
                      rw [hcard]
                      omega
                    exact ih ((k - 1) + Fintype.card {c : C // c ≠ cstar}) hlt
                      (le_rfl : (k - 1) + Fintype.card {c : C // c ≠ cstar} ≤
                        (k - 1) + Fintype.card {c : C // c ≠ cstar})
                      (removeCandidateInstance inst hk_ge_two cstar) hV
                  have hlow_step :
                      ∀ i0 : V,
                        u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ) →
                          ∃ S : Finset (Finset V),
                            S ⊆ availableTypes inst ∧
                            S.card ≤ k ∧
                            ∀ i : V,
                              u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
                    intro i0 hbelow
                    by_contra hno_cert
                    by_cases hV3 : Fintype.card V ≤ 3
                    · have hcount_le_voters :=
                        availableTypeCount_le_card_voters_of_strict_zeroOne_of_integralizable_boundary
                          inst u x hxfeas hxu hone hunonneg hk_ge_two hxstrict
                          hzero_step hone_step hno_cert
                      have hcount_gt : k + 1 < availableTypeCount inst := by
                        omega
                      omega
                    by_cases hV4 : Fintype.card V = 4
                    · exact hno_cert
                        (exists_selected_certificate_strict_zeroOne_card_four_of_integralizable_reductions
                          inst u x hk_ge_two hV4 hunonneg hxfeas hxu hone hxstrict
                          hdelete_step hzero_step hone_step hsize)
                    have hV5 : Fintype.card V = 5 := by
                      omega
                    by_cases hk2 : k = 2
                    · exact hno_cert
                        (exists_selected_certificate_strict_zeroOne_card_five_k_two_of_integralizable_reductions
                          inst u x hk2 hV5 hunonneg hxfeas hxu hone hxstrict
                          hdelete_step hzero_step
                          (fun y Rstar hyfeas hyu hRstar hyRstar => by
                            rcases hone_step y Rstar hyfeas hyu hRstar hyRstar with
                              ⟨cstar, hcstar, hint⟩
                            refine ⟨cstar, hcstar, ?_⟩
                            simpa using hint)
                          hsize)
                    have hcount_le_voters :=
                      availableTypeCount_le_card_voters_of_strict_zeroOne_of_integralizable_boundary
                        inst u x hxfeas hxu hone hunonneg hk_ge_two hxstrict
                        hzero_step hone_step hno_cert
                    have hk3 : k = 3 := by
                      rcases residual_k_eq_two_or_three_of_card_five
                          inst hk_ge_two hV5 hcount_le_voters hsize with hk2' | hk3'
                      · exact False.elim (hk2 hk2')
                      · exact hk3'
                    have hcount5 : availableTypeCount inst = 5 := by
                      omega
                    exact hno_cert
                      (selected_certificate_of_card_five_k_three_low_degree_voter
                        inst u x hk3 hV5 hunonneg hxfeas hxu hone hxstrict
                        hcount5 i0 hbelow)
                  have hred : StrictZeroOneReductionData inst u hk_ge_two := by
                    exact
                      { deleteVoter := hdelete_step,
                        zeroBoundary := hzero_step,
                        oneBoundary := hone_step,
                        lowDegree := hlow_step }
                  exact typeIntegrallyFeasible_of_strict_zeroOne_five_of_reductionData
                    inst u x hk_ge_two hV hunonneg hxfeas hxu hone hxstrict hred hsize

theorem typeIntegralizable_of_card_voters_le_five
    (inst : ABCInstance V C k)
    (hV : Fintype.card V ≤ 5) :
    TypeIntegralizable inst := by
  exact typeIntegralizable_of_card_voters_le_five_aux (k + Fintype.card C) le_rfl inst hV


end ABCVoting.Existence.CoreFewVoters
