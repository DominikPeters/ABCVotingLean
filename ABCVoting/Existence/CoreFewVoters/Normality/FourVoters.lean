import ABCVoting.Existence.CoreFewVoters.Normality.Reductions

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

universe u v

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/--
Roadmap item for the outer induction: deleting a voter strictly decreases the
voter bound. This is the recursive ingredient needed for zero-utility voter
reductions in the `n ≤ 4` proof.
-/
theorem typeIntegralizable_of_card_voters_le_four_delete_voter_step (n m : ℕ)
    (ihn :
      ∀ n' < n, ∀ {k : ℕ} {V : Type u} {C : Type v}
        [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C],
          Fintype.card V ≤ n' →
          n' ≤ 4 →
          k + Fintype.card C ≤ m →
          (inst : ABCInstance V C k) →
          TypeIntegralizable inst)
    {k : ℕ} {V : Type u} {C : Type v} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (inst : ABCInstance V C k)
    (hVn : Fintype.card V ≤ n)
    (hn4 : n ≤ 4)
    (hmeasure : k + Fintype.card C ≤ m)
    (i0 : V) :
    TypeIntegralizable (deleteVoterInstance inst i0) := by
  have hlt : Fintype.card {i : V // i ≠ i0} < n := by
    exact lt_of_lt_of_le (card_deleteVoter_lt i0) hVn
  exact ihn (Fintype.card {i : V // i ≠ i0}) hlt le_rfl (by omega)
    hmeasure (deleteVoterInstance inst i0)

/--
Combined induction for the `n ≤ 4` theorem, using the single measure `n + m`.
Deleting a voter decreases `n`; candidate-boundary reductions decrease `m`.
The strict zero-one residual branch is discharged by the finite certificate
lemmas for at most three voters and exactly four voters.
-/
theorem typeIntegralizable_of_card_voters_le_four_measure_aux (s : ℕ) :
    ∀ {n m k : ℕ} {V : Type u} {C : Type v}
      [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C],
      n + m ≤ s →
      Fintype.card V ≤ n →
      n ≤ 4 →
      k + Fintype.card C ≤ m →
      (inst : ABCInstance V C k) →
      TypeIntegralizable inst := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
  intro n m k V C _ _ _ _ hs hVn hn4 hmeasure inst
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
    · have hk_ge_two : 2 ≤ k := by
        have hk_ne_zero : k ≠ 0 := Nat.ne_of_gt inst.k_pos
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
            have hltm :
                (k - 1) + Fintype.card {c : C // c ≠ cstar} < m := by
              rw [hcard]
              omega
            have hlts :
                n + ((k - 1) + Fintype.card {c : C // c ≠ cstar}) < s := by
              omega
            exact ih (n + ((k - 1) + Fintype.card {c : C // c ≠ cstar})) hlts
              le_rfl hVn hn4 le_rfl (removeCandidateInstance inst hk_ge_two cstar)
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
              have hltm :
                  (k - 1) + Fintype.card {c : C // c ≠ cstar} < m := by
                rw [hcard]
                omega
              have hlts :
                  n + ((k - 1) + Fintype.card {c : C // c ≠ cstar}) < s := by
                omega
              exact ih (n + ((k - 1) + Fintype.card {c : C // c ≠ cstar})) hlts
                le_rfl hVn hn4 le_rfl (removeCandidateInstance inst hk_ge_two cstar)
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
                have hltm :
                    k + Fintype.card {c : C // c ≠ cstar} < m := by
                  rw [hcard]
                  omega
                have hlts :
                    n + (k + Fintype.card {c : C // c ≠ cstar}) < s := by
                  omega
                exact ih (n + (k + Fintype.card {c : C // c ≠ cstar})) hlts
                  le_rfl hVn hn4 le_rfl (deleteCandidateInstance inst cstar hkcard)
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
                  have hltm :
                      k + Fintype.card {c : C // c ≠ cstar} < m := by
                    rw [hcard]
                    omega
                  have hlts :
                      n + (k + Fintype.card {c : C // c ≠ cstar}) < s := by
                    omega
                  exact ih (n + (k + Fintype.card {c : C // c ≠ cstar})) hlts
                    le_rfl hVn hn4 le_rfl (deleteCandidateInstance inst cstar hkcard)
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
                  have hdelete_step :
                      ∀ i0 : V, u i0 = 0 →
                        TypeIntegralizable (deleteVoterInstance inst i0) := by
                    intro i0 _hui0
                    have hltV : Fintype.card {i : V // i ≠ i0} < Fintype.card V :=
                      card_deleteVoter_lt i0
                    have hlts : Fintype.card {i : V // i ≠ i0} + m < s := by
                      omega
                    exact ih (Fintype.card {i : V // i ≠ i0} + m) hlts
                      le_rfl le_rfl (by omega) hmeasure (deleteVoterInstance inst i0)
                  have hzero_step :
                      ∀ (y : TypeFractionalCommittee V) (Rstar : Finset V),
                        IsTypeFractionalFeasibleTotal inst y →
                        (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i) →
                        Rstar ∈ availableTypes inst → y Rstar = 0 →
                          ∃ cstar : C, ∃ hkcard : k ≤ Fintype.card C - 1,
                            candidateType inst cstar = Rstar ∧
                              TypeIntegralizable (deleteCandidateInstance inst cstar hkcard) := by
                    intro y Rstar _hyfeas _hyu hRstar _hyRstar
                    rcases exists_candidate_of_availableType inst hRstar with ⟨cstar, hcstar⟩
                    have hcount_eq_total :
                        availableTypeCount inst = ∑ R : Finset V, supply inst R :=
                      availableTypeCount_eq_totalSupply_of_zeroOneSupply inst hone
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
                    have hltm :
                        k + Fintype.card {c : C // c ≠ cstar} < m := by
                      rw [hcard]
                      omega
                    have hlts :
                        n + (k + Fintype.card {c : C // c ≠ cstar}) < s := by
                      omega
                    exact ih (n + (k + Fintype.card {c : C // c ≠ cstar})) hlts
                      le_rfl hVn hn4 le_rfl (deleteCandidateInstance inst cstar hkcard)
                  have hone_step :
                      ∀ (y : TypeFractionalCommittee V) (Rstar : Finset V),
                        IsTypeFractionalFeasibleTotal inst y →
                        (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility y i) →
                        Rstar ∈ availableTypes inst → 1 ≤ y Rstar →
                          ∃ cstar : C,
                            candidateType inst cstar = Rstar ∧
                              TypeIntegralizable (removeCandidateInstance inst hk_ge_two cstar) := by
                    intro y Rstar _hyfeas _hyu hRstar _hyRstar
                    rcases exists_candidate_of_availableType inst hRstar with ⟨cstar, hcstar⟩
                    refine ⟨cstar, hcstar, ?_⟩
                    have hcard :
                        Fintype.card {c : C // c ≠ cstar} = Fintype.card C - 1 := by
                      rw [Fintype.card_subtype_compl]
                      simp
                    have hltm :
                        (k - 1) + Fintype.card {c : C // c ≠ cstar} < m := by
                      rw [hcard]
                      omega
                    have hlts :
                        n + ((k - 1) + Fintype.card {c : C // c ≠ cstar}) < s := by
                      omega
                    exact ih (n + ((k - 1) + Fintype.card {c : C // c ≠ cstar})) hlts
                      le_rfl hVn hn4 le_rfl (removeCandidateInstance inst hk_ge_two cstar)
                  by_cases hV3 : Fintype.card V ≤ 3
                  · rcases exists_selected_certificate_strict_zeroOne_card_le_three_of_integralizable_reductions
                        inst u x hk_ge_two hV3 hunonneg hxfeas hxu hone hxstrict
                        hzero_step hone_step hsize with
                      ⟨S, hSsub, hSsize, hSu⟩
                    exact typeIntegrallyFeasible_of_selected_types inst u S hSsub hSsize hSu
                  · have hV4 : Fintype.card V = 4 := by
                      omega
                    rcases exists_selected_certificate_strict_zeroOne_card_four_of_integralizable_reductions
                        inst u x hk_ge_two hV4 hunonneg hxfeas hxu hone hxstrict
                        hdelete_step hzero_step hone_step hsize with
                      ⟨S, hSsub, hSsize, hSu⟩
                    exact typeIntegrallyFeasible_of_selected_types inst u S hSsub hSsize hSu

theorem typeIntegralizable_of_card_voters_le_four_aux (n m : ℕ) :
    ∀ {k : ℕ} {V : Type u} {C : Type v} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C],
      Fintype.card V ≤ n →
      n ≤ 4 →
      k + Fintype.card C ≤ m →
      (inst : ABCInstance V C k) →
      TypeIntegralizable inst := by
  exact typeIntegralizable_of_card_voters_le_four_measure_aux (n + m) le_rfl

theorem typeIntegralizable_of_card_voters_le_four_nested
    (inst : ABCInstance V C k)
    (hV : Fintype.card V ≤ 4) :
    TypeIntegralizable inst := by
  exact typeIntegralizable_of_card_voters_le_four_aux
    (Fintype.card V) (k + Fintype.card C) (le_rfl) (by omega) le_rfl inst

theorem typeIntegralizable_restrictVoterFinsetInstance_of_card_voters_le_five_nested
    (inst : ABCInstance V C k) (A : Finset V)
    (hAcard : A.card ≤ 4) :
    TypeIntegralizable (restrictVoterFinsetInstance inst A) := by
  have hcard : Fintype.card (Agenda V A) ≤ 4 := by
    simpa [Agenda.instFintype] using hAcard
  exact typeIntegralizable_of_card_voters_le_four_nested
    (restrictVoterFinsetInstance inst A) hcard

end ABCVoting.Existence.CoreFewVoters
