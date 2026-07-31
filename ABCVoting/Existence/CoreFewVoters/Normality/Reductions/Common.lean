import ABCVoting.Existence.CoreFewVoters.Normality.Basic

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

lemma sum_supply_eq_availableTypeCount_of_zeroOneSupply
    (inst : ABCInstance V C k)
    (hone : IsZeroOneSupply inst) :
    (∑ R : Finset V, supply inst R) = availableTypeCount inst := by
  unfold availableTypeCount
  calc
    (∑ R : Finset V, supply inst R) =
        ∑ R : Finset V, if R ∈ availableTypes inst then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro R _hR
          by_cases hR : R ∈ availableTypes inst
          · have hpos : 0 < supply inst R := (mem_availableTypes_iff inst R).mp hR
            have hle : supply inst R ≤ 1 := hone R
            have honeR : supply inst R = 1 := by omega
            simp [hR, honeR]
          · have hnotpos : ¬ 0 < supply inst R := by
              intro hpos
              exact hR ((mem_availableTypes_iff inst R).mpr hpos)
            have hzero : supply inst R = 0 := Nat.eq_zero_of_not_pos hnotpos
            simp [hR, hzero]
    _ = (availableTypes inst).card := by
          rw [← Finset.sum_filter]
          norm_num
          have hsets :
              (Finset.univ.filter fun R : Finset V => 0 < supply inst R) =
                availableTypes inst := by
            ext R
            simp [availableTypes]
          exact congrArg Finset.card hsets

lemma voterTypeDegree_le_availableTypeCount (inst : ABCInstance V C k) (i : V) :
    voterTypeDegree inst i ≤ availableTypeCount inst := by
  unfold voterTypeDegree availableTypeCount
  exact Finset.card_filter_le _ _

lemma sum_voterTypeDegree_eq_sum_availableTypes_card
    (inst : ABCInstance V C k) :
    (∑ i : V, voterTypeDegree inst i) =
      ∑ R ∈ availableTypes inst, R.card := by
  unfold voterTypeDegree
  simp_rw [Finset.card_eq_sum_ones]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

lemma typeFractional_eq_zero_of_supply_zero
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V) (R : Finset V)
    (hx : IsTypeFractionalFeasibleTotal inst x)
    (hsupply : supply inst R = 0) :
    x R = 0 := by
  have hle : x R ≤ 0 := by
    have h := (hx.1 R).2
    simpa [hsupply] using h
  exact le_antisymm hle (hx.1 R).1

lemma typeFractional_eq_zero_of_not_available
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V) (R : Finset V)
    (hx : IsTypeFractionalFeasibleTotal inst x)
    (hR : R ∉ availableTypes inst) :
    x R = 0 := by
  have hsupply : supply inst R = 0 := by
    have hnotpos : ¬ 0 < supply inst R := by
      simpa using hR
    exact Nat.eq_zero_of_not_pos hnotpos
  exact typeFractional_eq_zero_of_supply_zero inst x R hx hsupply

lemma voterTypeDegree_pos_of_fractionalUtility_pos
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V) (i : V)
    (hx : IsTypeFractionalFeasibleTotal inst x)
    (hpos : 0 < typeFractionalUtility x i) :
    0 < voterTypeDegree inst i := by
  by_contra hdeg
  simp only [not_lt] at hdeg
  have hzero_terms : ∀ R : Finset V, i ∈ R → x R = 0 := by
    intro R hiR
    have hnotAvail : R ∉ availableTypes inst := by
      intro hR
      have hmem : R ∈ (availableTypes inst).filter fun R => i ∈ R := by
        simp [hR, hiR]
      have : 0 < voterTypeDegree inst i := by
        unfold voterTypeDegree
        exact Finset.card_pos.mpr ⟨R, hmem⟩
      exact (not_lt_of_ge hdeg) this
    have hsupply0 : supply inst R = 0 := by
      have hnotpos : ¬ 0 < supply inst R := by
        simpa using hnotAvail
      exact Nat.eq_zero_of_not_pos hnotpos
    have hle0 : x R ≤ 0 := by
      have hle := (hx.1 R).2
      simpa [hsupply0] using hle
    exact le_antisymm hle0 (hx.1 R).1
  have hutil0 : typeFractionalUtility x i = 0 := by
    unfold typeFractionalUtility
    apply Finset.sum_eq_zero
    intro R _hR
    by_cases hiR : i ∈ R
    · simp [hiR, hzero_terms R hiR]
    · simp [hiR]
  linarith

lemma sum_typeFractional_eq_sum_availableTypes
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V)
    (hx : IsTypeFractionalFeasibleTotal inst x) :
    (∑ R : Finset V, x R) = ∑ R ∈ availableTypes inst, x R := by
  symm
  apply Finset.sum_subset
  · intro R _hR
    simp
  · intro R _hRuniv hRnot
    exact typeFractional_eq_zero_of_not_available inst x R hx hRnot

lemma typeFractionalUtility_le_totalSize_of_nonneg
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V) (i : V)
    (hx : IsTypeFractionalFeasibleTotal inst x) :
    typeFractionalUtility x i ≤ ∑ R : Finset V, x R := by
  unfold typeFractionalUtility
  apply Finset.sum_le_sum
  intro R _hR
  by_cases hiR : i ∈ R
  · simp [hiR]
  · simp [hiR, (hx.1 R).1]

lemma typeFractionalUtility_le_budget
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V) (i : V)
    (hx : IsTypeFractionalFeasibleTotal inst x) :
    typeFractionalUtility x i ≤ (k : ℝ) := by
  exact le_trans (typeFractionalUtility_le_totalSize_of_nonneg inst x i hx) hx.2

lemma typeFractionalUtility_le_voterTypeSupply
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V) (i : V)
    (hx : IsTypeFractionalFeasibleTotal inst x) :
    typeFractionalUtility x i ≤
      ∑ R : Finset V, if R ∈ availableTypes inst ∧ i ∈ R then (supply inst R : ℝ) else 0 := by
  unfold typeFractionalUtility
  apply Finset.sum_le_sum
  intro R _hR
  by_cases hiR : i ∈ R
  · by_cases hAvail : R ∈ availableTypes inst
    · simp [hiR, hAvail, (hx.1 R).2]
    · have hxR0 := typeFractional_eq_zero_of_not_available inst x R hx hAvail
      simp [hiR, hAvail, hxR0]
  · simp [hiR]

lemma typeFractionalUtility_eq_sum_availableTypes_filter
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V) (i : V)
    (hx : IsTypeFractionalFeasibleTotal inst x) :
    typeFractionalUtility x i =
      ∑ R ∈ (availableTypes inst).filter fun R => i ∈ R, x R := by
  unfold typeFractionalUtility
  symm
  calc
    (∑ R ∈ (availableTypes inst).filter fun R => i ∈ R, x R) =
        ∑ R ∈ (availableTypes inst).filter fun R => i ∈ R,
          (if i ∈ R then x R else 0) := by
          apply Finset.sum_congr rfl
          intro R hR
          have hiR : i ∈ R := (Finset.mem_filter.mp hR).2
          simp [hiR]
    _ = ∑ R : Finset V, if i ∈ R then x R else 0 := by
          apply Finset.sum_subset
          · intro R _hR
            simp
          · intro R _hRuniv hRnot
            by_cases hiR : i ∈ R
            · have hnotAvail : R ∉ availableTypes inst := by
                intro hAvail
                exact hRnot (by simp [hAvail, hiR])
              have hxR0 := typeFractional_eq_zero_of_not_available inst x R hx hnotAvail
              simp [hiR, hxR0]
            · simp [hiR]

lemma typeFractionalUtility_le_voterTypeDegree_of_zeroOneSupply
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V) (i : V)
    (hx : IsTypeFractionalFeasibleTotal inst x)
    (hone : IsZeroOneSupply inst) :
    typeFractionalUtility x i ≤ (voterTypeDegree inst i : ℝ) := by
  refine le_trans (typeFractionalUtility_le_voterTypeSupply inst x i hx) ?_
  unfold voterTypeDegree
  calc
    (∑ R : Finset V,
        if R ∈ availableTypes inst ∧ i ∈ R then (supply inst R : ℝ) else 0)
        ≤ ∑ R : Finset V, if R ∈ availableTypes inst ∧ i ∈ R then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro R _hR
          by_cases h : 0 < supply inst R ∧ i ∈ R
          · simp [h, by exact_mod_cast hone R]
          · simp [h]
    _ = (((availableTypes inst).filter fun R => i ∈ R).card : ℝ) := by
          rw [← Finset.sum_filter]
          norm_num
          have hsets :
              (Finset.univ.filter fun R : Finset V => 0 < supply inst R ∧ i ∈ R) =
                ((availableTypes inst).filter fun R => i ∈ R) := by
            ext R
            simp [availableTypes]
          exact congrArg Finset.card hsets

lemma utility_le_voterTypeDegree_of_zeroOneSupply
    (inst : ABCInstance V C k) (u : V → ℤ) (i : V)
    (hfrac : TypeFractionallyFeasibleUtility inst u)
    (hone : IsZeroOneSupply inst) :
    u i ≤ (voterTypeDegree inst i : ℤ) := by
  rcases hfrac with ⟨x, hxfeas, hxu⟩
  have hreal : (u i : ℝ) ≤ (voterTypeDegree inst i : ℝ) :=
    le_trans (hxu i)
      (typeFractionalUtility_le_voterTypeDegree_of_zeroOneSupply inst x i hxfeas hone)
  exact_mod_cast hreal

lemma voterTypeDegree_pos_of_utility_pos
    (inst : ABCInstance V C k) (u : V → ℤ) (i : V)
    (hfrac : TypeFractionallyFeasibleUtility inst u)
    (hui : 0 < u i) :
    0 < voterTypeDegree inst i := by
  rcases hfrac with ⟨x, hxfeas, hxu⟩
  have hutilpos : 0 < typeFractionalUtility x i :=
    lt_of_lt_of_le (by exact_mod_cast hui) (hxu i)
  exact voterTypeDegree_pos_of_fractionalUtility_pos inst x i hxfeas hutilpos

lemma typeFractionalUtility_lt_voterTypeDegree_of_weights_lt_one
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V) (i : V)
    (hx : IsTypeFractionalFeasibleTotal inst x)
    (hxlt : ∀ R : Finset V, R ∈ availableTypes inst → x R < 1)
    (hdegpos : 0 < voterTypeDegree inst i) :
    typeFractionalUtility x i < (voterTypeDegree inst i : ℝ) := by
  let S := (availableTypes inst).filter fun R => i ∈ R
  have hutil : typeFractionalUtility x i = ∑ R ∈ S, x R := by
    unfold typeFractionalUtility
    symm
    calc
      (∑ R ∈ S, x R) = ∑ R ∈ S, (if i ∈ R then x R else 0) := by
        apply Finset.sum_congr rfl
        intro R hR
        have hiR : i ∈ R := (Finset.mem_filter.mp hR).2
        simp [hiR]
      _ = ∑ R : Finset V, if i ∈ R then x R else 0 := by
        apply Finset.sum_subset
        · intro R _hR
          simp
        · intro R _hRuniv hRnot
          by_cases hiR : i ∈ R
          · have hnotAvail : R ∉ availableTypes inst := by
              intro hAvail
              exact hRnot (by simp [S, hAvail, hiR])
            have hxR0 := typeFractional_eq_zero_of_not_available inst x R hx hnotAvail
            simp [hiR, hxR0]
          · simp [hiR]
  have hdeg : voterTypeDegree inst i = S.card := by rfl
  rw [hutil, hdeg]
  have hones : (S.card : ℝ) = ∑ R ∈ S, (1 : ℝ) := by simp
  rw [hones]
  apply Finset.sum_lt_sum
  · intro R hR
    exact le_of_lt (hxlt R (by simpa [S] using (Finset.mem_filter.mp hR).1))
  · rcases Finset.card_pos.mp (by simpa [hdeg] using hdegpos) with ⟨R, hR⟩
    refine ⟨R, hR, ?_⟩
    exact hxlt R (by simpa [S] using (Finset.mem_filter.mp hR).1)

lemma utility_le_degree_sub_one_of_weights_lt_one
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hfrac : TypeFractionallyFeasibleUtility inst u)
    (hxlt_all : ∀ x : TypeFractionalCommittee V,
      IsTypeFractionalFeasibleTotal inst x →
      (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) →
      ∀ R : Finset V, R ∈ availableTypes inst → x R < 1) :
    ∀ i : V, u i ≤ ((voterTypeDegree inst i - 1 : ℕ) : ℤ) := by
  rcases hfrac with ⟨x, hxfeas, hxu⟩
  intro i
  by_cases hui0 : u i = 0
  · rw [hui0]
    exact Int.natCast_nonneg _
  · have hui_pos : 0 < u i := lt_of_le_of_ne (hunonneg i) (Ne.symm hui0)
    have hdegpos : 0 < voterTypeDegree inst i :=
      voterTypeDegree_pos_of_utility_pos inst u i ⟨x, hxfeas, hxu⟩ hui_pos
    have hlt : (u i : ℝ) < (voterTypeDegree inst i : ℝ) :=
      lt_of_le_of_lt (hxu i)
        (typeFractionalUtility_lt_voterTypeDegree_of_weights_lt_one inst x i hxfeas
          (hxlt_all x hxfeas hxu) hdegpos)
    have hint_lt : u i < (voterTypeDegree inst i : ℤ) := by
      exact_mod_cast hlt
    have hdeg_sub :
        (voterTypeDegree inst i : ℤ) - 1 =
          ((voterTypeDegree inst i - 1 : ℕ) : ℤ) := by
      omega
    rw [← hdeg_sub]
    omega

lemma exists_type_pos_weight_of_fractionalUtility_pos
    (x : TypeFractionalCommittee V) (i : V)
    (hxnonneg : ∀ R : Finset V, 0 ≤ x R)
    (hpos : 0 < typeFractionalUtility x i) :
    ∃ R : Finset V, i ∈ R ∧ 0 < x R := by
  by_contra hnone
  push_neg at hnone
  have hutil0 : typeFractionalUtility x i = 0 := by
    unfold typeFractionalUtility
    apply Finset.sum_eq_zero
    intro R _hR
    by_cases hiR : i ∈ R
    · have hxle : x R ≤ 0 := hnone R hiR
      have hx0 : x R = 0 := le_antisymm hxle (hxnonneg R)
      simp [hiR, hx0]
    · simp [hiR]
  linarith

lemma typeFractionalUtility_add_weight_le_total_of_not_mem
    (x : TypeFractionalCommittee V) (i : V) (R : Finset V)
    (hxnonneg : ∀ S : Finset V, 0 ≤ x S)
    (hRi : i ∉ R) :
    typeFractionalUtility x i + x R ≤ ∑ S : Finset V, x S := by
  unfold typeFractionalUtility
  have hsingle : (∑ S : Finset V, if S = R then x R else 0) = x R := by
    rw [Finset.sum_eq_single R]
    · simp
    · intro S _hS hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ R))
  have hsum : (∑ S : Finset V,
      ((if i ∈ S then x S else 0) + (if S = R then x R else 0))) =
      (∑ S : Finset V, if i ∈ S then x S else 0) + x R := by
    rw [Finset.sum_add_distrib, hsingle]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro S _hS
  by_cases hSi : i ∈ S
  · by_cases hSR : S = R
    · subst hSR
      exact False.elim (hRi hSi)
    · simp [hSi, hSR]
  · by_cases hSR : S = R
    · subst hSR
      simp [hRi]
    · simp [hSi, hSR, hxnonneg S]

lemma sum_typeFractionalUtility_eq_weighted_sum
    (x : TypeFractionalCommittee V) :
    (∑ i : V, typeFractionalUtility x i) =
      ∑ R : Finset V, (R.card : ℝ) * x R := by
  unfold typeFractionalUtility
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro R _hR
  rw [← Finset.sum_filter]
  norm_num

lemma sum_utility_lower_bound_le_fractional
    (u : V → ℤ) (x : TypeFractionalCommittee V)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) :
    (∑ i : V, (u i : ℝ)) ≤ ∑ i : V, typeFractionalUtility x i := by
  exact Finset.sum_le_sum fun i _hi => hxu i

lemma positive_weight_contains_of_utility_ge_one
    (inst : ABCInstance V C 1) (x : TypeFractionalCommittee V) (i : V) (R : Finset V)
    (hx : IsTypeFractionalFeasibleTotal inst x)
    (hutil : (1 : ℝ) ≤ typeFractionalUtility x i)
    (hRpos : 0 < x R) :
    i ∈ R := by
  by_contra hRi
  have hle :=
    typeFractionalUtility_add_weight_le_total_of_not_mem x i R (fun S => (hx.1 S).1) hRi
  have htotal : ∑ S : Finset V, x S ≤ (1 : ℝ) := by
    simpa using hx.2
  linarith

/--
Normality/integralizability at the approval-pattern level for at most five
voters. This is the remaining combinatorial theorem from the paper.
-/
lemma typeIntegrallyFeasibleUtility_zero
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hzero : ∀ i : V, u i = 0) :
    TypeIntegrallyFeasibleUtility inst u := by
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩
  · intro R
    simp
  · simp [typeCommitteeSize]
  · intro i
    simp [hzero i, typeCommitteeUtility]

omit [Fintype V] [DecidableEq V] in
lemma exists_pos_of_nonneg_not_all_zero
    (u : V → ℤ) (hunonneg : ∀ i : V, 0 ≤ u i)
    (hnotzero : ¬ ∀ i : V, u i = 0) :
    ∃ i : V, 0 < u i := by
  push_neg at hnotzero
  rcases hnotzero with ⟨i, hi⟩
  refine ⟨i, lt_of_le_of_ne (hunonneg i) ?_⟩
  exact Ne.symm hi

theorem typeIntegralizable_of_isEmpty [IsEmpty V]
    (inst : ABCInstance V C k) :
    TypeIntegralizable inst := by
  intro u _hunonneg _hfrac
  exact typeIntegrallyFeasibleUtility_zero inst u (by
    intro i
    exact False.elim (isEmptyElim i))

theorem typeIntegralizable_of_committeeSize_one
    (inst : ABCInstance V C 1) :
    TypeIntegralizable inst := by
  intro u hunonneg hfrac
  by_cases hzero : ∀ i : V, u i = 0
  · exact typeIntegrallyFeasibleUtility_zero inst u hzero
  · rcases hfrac with ⟨x, hxfeas, hxu⟩
    rcases exists_pos_of_nonneg_not_all_zero u hunonneg hzero with ⟨i0, hui0⟩
    have hutilpos : 0 < typeFractionalUtility x i0 := by
      exact lt_of_lt_of_le (by exact_mod_cast hui0) (hxu i0)
    rcases exists_type_pos_weight_of_fractionalUtility_pos x i0
        (fun R => (hxfeas.1 R).1) hutilpos with
      ⟨Rstar, _hi0R, hxRstar_pos⟩
    refine ⟨fun R => if R = Rstar then 1 else 0, ?_, ?_, ?_⟩
    · intro R
      by_cases hR : R = Rstar
      · have hsup_pos : 0 < supply inst R := by
          have hle := (hxfeas.1 Rstar).2
          by_contra hs
          have hs0 : supply inst Rstar = 0 := by
            rw [← hR]
            exact Nat.eq_zero_of_not_pos hs
          have hxle0 : x Rstar ≤ 0 := by
            simpa [hs0] using hle
          linarith
        simp [hR]
        rw [hR] at hsup_pos
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hsup_pos)
      · simp [hR]
    · unfold typeCommitteeSize
      rw [Finset.sum_eq_single Rstar]
      · simp
      · intro R _hRuniv hne
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ Rstar))
    · intro j
      by_cases huj0 : u j = 0
      · rw [huj0]
        exact Int.natCast_nonneg _
      · have hujpos : 0 < u j := lt_of_le_of_ne (hunonneg j) (Ne.symm huj0)
        have hutil_ge_one : (1 : ℝ) ≤ typeFractionalUtility x j := by
          exact le_trans (by exact_mod_cast hujpos) (hxu j)
        have hjR : j ∈ Rstar :=
          positive_weight_contains_of_utility_ge_one inst x j Rstar hxfeas
            hutil_ge_one hxRstar_pos
        have huj_le_one_real : (u j : ℝ) ≤ (1 : ℝ) := by
          exact le_trans (hxu j) (by
            simpa using typeFractionalUtility_le_budget inst x j hxfeas)
        have huj_le_one : u j ≤ (1 : ℤ) := by
          exact_mod_cast huj_le_one_real
        have hcomm : typeCommitteeUtility (fun R => if R = Rstar then 1 else 0) j = 1 := by
          unfold typeCommitteeUtility
          rw [Finset.sum_eq_single Rstar]
          · simp [hjR]
          · intro R _hRuniv hne
            simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ Rstar))
        rw [hcomm]
        exact huj_le_one

lemma exists_availableType_of_nonzero_fractionally_feasible
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hnotzero : ¬ ∀ i : V, u i = 0)
    (hfrac : TypeFractionallyFeasibleUtility inst u) :
    0 < availableTypeCount inst := by
  rcases exists_pos_of_nonneg_not_all_zero u hunonneg hnotzero with ⟨i, hui⟩
  rcases hfrac with ⟨x, hxfeas, hxu⟩
  have hutilpos : 0 < typeFractionalUtility x i := by
    exact lt_of_lt_of_le (by exact_mod_cast hui) (hxu i)
  exact lt_of_lt_of_le
    (voterTypeDegree_pos_of_fractionalUtility_pos inst x i hxfeas hutilpos)
    (voterTypeDegree_le_availableTypeCount inst i)

theorem typeIntegralizable_of_availableTypeCount_eq_zero
    (inst : ABCInstance V C k)
    (hcount : availableTypeCount inst = 0) :
    TypeIntegralizable inst := by
  intro u hunonneg hfrac
  by_cases hzero : ∀ i : V, u i = 0
  · exact typeIntegrallyFeasibleUtility_zero inst u hzero
  · have hpos :=
      exists_availableType_of_nonzero_fractionally_feasible inst u hunonneg hzero hfrac
    rw [hcount] at hpos
    exact False.elim (Nat.lt_irrefl 0 hpos)

theorem typeIntegralizable_of_availableTypeCount_eq_one
    (inst : ABCInstance V C k)
    (hcount : availableTypeCount inst = 1) :
    TypeIntegralizable inst := by
  intro u hunonneg hfrac
  rcases Finset.card_eq_one.mp hcount with ⟨Rstar, hRstar⟩
  rcases hfrac with ⟨x, hxfeas, hxu⟩
  refine ⟨fun R => if R = Rstar then min k (supply inst Rstar) else 0, ?_, ?_, ?_⟩
  · intro R
    by_cases hR : R = Rstar
    · subst R
      simp
    · simp [hR]
  · unfold typeCommitteeSize
    rw [Finset.sum_eq_single Rstar]
    · simpa using Nat.min_le_left k (supply inst Rstar)
    · intro R _hRuniv hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ Rstar))
  · intro i
    by_cases hi : i ∈ Rstar
    · have hutil_eq : typeFractionalUtility x i = x Rstar := by
        unfold typeFractionalUtility
        rw [Finset.sum_eq_single Rstar]
        · simp [hi]
        · intro R _hRuniv hne
          have hnotAvail : R ∉ availableTypes inst := by
            rw [hRstar]
            simp [hne]
          have hxR0 := typeFractional_eq_zero_of_not_available inst x R hxfeas hnotAvail
          by_cases hiR : i ∈ R <;> simp [hiR, hxR0]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ Rstar))
      have hxleK : x Rstar ≤ (k : ℝ) := by
        rw [← hutil_eq]
        exact typeFractionalUtility_le_budget inst x i hxfeas
      have hxleSupply : x Rstar ≤ (supply inst Rstar : ℝ) := (hxfeas.1 Rstar).2
      have hreal : (u i : ℝ) ≤ (min k (supply inst Rstar) : ℝ) := by
        exact le_trans (hxu i) (by simp [hutil_eq, hxleK, hxleSupply])
      have hint : u i ≤ ((min k (supply inst Rstar) : ℕ) : ℤ) := by
        exact_mod_cast hreal
      have hcomm :
          typeCommitteeUtility
              (fun R => if R = Rstar then min k (supply inst Rstar) else 0) i =
            min k (supply inst Rstar) := by
        unfold typeCommitteeUtility
        rw [Finset.sum_eq_single Rstar]
        · simp [hi]
        · intro R _hRuniv hne
          simp [hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ Rstar))
      rw [hcomm]
      exact hint
    · have hutil_zero : typeFractionalUtility x i = 0 := by
        unfold typeFractionalUtility
        apply Finset.sum_eq_zero
        intro R _hRuniv
        by_cases hiR : i ∈ R
        · have hnotRstar : R ≠ Rstar := by
            intro hEq
            subst R
            exact hi hiR
          have hnotAvail : R ∉ availableTypes inst := by
            rw [hRstar]
            simp [hnotRstar]
          have hxR0 := typeFractional_eq_zero_of_not_available inst x R hxfeas hnotAvail
          simp [hiR, hxR0]
        · simp [hiR]
      have hui0 : u i = 0 := by
        have hreal : (u i : ℝ) ≤ 0 := by
          simpa [hutil_zero] using hxu i
        have hint : u i ≤ 0 := by
          exact_mod_cast hreal
        exact le_antisymm hint (hunonneg i)
      rw [hui0]
      exact Int.natCast_nonneg _

theorem typeIntegralizable_of_availableTypeCount_le_one
    (inst : ABCInstance V C k)
    (hcount : availableTypeCount inst ≤ 1) :
    TypeIntegralizable inst := by
  rcases Nat.eq_zero_or_pos (availableTypeCount inst) with hzero | hpos
  · exact typeIntegralizable_of_availableTypeCount_eq_zero inst hzero
  · have hcount1 : availableTypeCount inst = 1 := by omega
    exact typeIntegralizable_of_availableTypeCount_eq_one inst hcount1

theorem typeIntegralizable_of_zeroOneSupply_availableTypeCount_le_k
    (inst : ABCInstance V C k)
    (hone : IsZeroOneSupply inst)
    (hcount : availableTypeCount inst ≤ k) :
    TypeIntegralizable inst := by
  intro u _hunonneg hfrac
  refine ⟨fun R => if R ∈ availableTypes inst then 1 else 0, ?_, ?_, ?_⟩
  · intro R
    by_cases hR : R ∈ availableTypes inst
    · have hpos : 0 < supply inst R := (mem_availableTypes_iff inst R).mp hR
      have hle : supply inst R ≤ 1 := hone R
      have hsupply : supply inst R = 1 := by omega
      simp [hR, hsupply]
    · simp [hR]
  · unfold typeCommitteeSize
    rw [← Finset.sum_filter]
    norm_num
    have hsets :
        (Finset.univ.filter fun R : Finset V => R ∈ availableTypes inst) =
          availableTypes inst := by
      ext R
      simp
    simpa [availableTypeCount, availableTypes] using hcount
  · intro i
    have hu_le_degree := utility_le_voterTypeDegree_of_zeroOneSupply inst u i hfrac hone
    have hcomm :
        typeCommitteeUtility (fun R => if R ∈ availableTypes inst then 1 else 0) i =
          voterTypeDegree inst i := by
      unfold typeCommitteeUtility voterTypeDegree
      rw [← Finset.sum_filter]
      norm_num
      have hsets :
          ((Finset.univ.filter fun R : Finset V => i ∈ R).filter fun R =>
              0 < supply inst R) =
            ((availableTypes inst).filter fun R => i ∈ R) := by
        ext R
        simp [availableTypes, and_comm]
      exact congrArg Finset.card hsets
    rw [hcomm]
    exact hu_le_degree

theorem typeIntegralizable_of_totalSupply_le_k
    (inst : ABCInstance V C k)
    (hsupply : (∑ R : Finset V, supply inst R) ≤ k) :
    TypeIntegralizable inst := by
  intro u _hunonneg hfrac
  rcases hfrac with ⟨x, hxfeas, hxu⟩
  refine ⟨fun R => supply inst R, ?_, ?_, ?_⟩
  · intro R
    exact le_rfl
  · simpa [typeCommitteeSize] using hsupply
  · intro i
    have hreal :
        (u i : ℝ) ≤
          ∑ R : Finset V,
            if R ∈ availableTypes inst ∧ i ∈ R then (supply inst R : ℝ) else 0 :=
      le_trans (hxu i) (typeFractionalUtility_le_voterTypeSupply inst x i hxfeas)
    have hcomm :
        typeCommitteeUtility (fun R => supply inst R) i =
          ∑ R : Finset V,
            if R ∈ availableTypes inst ∧ i ∈ R then supply inst R else 0 := by
      unfold typeCommitteeUtility
      apply Finset.sum_congr rfl
      intro R _hR
      by_cases hiR : i ∈ R
      · by_cases hAvail : R ∈ availableTypes inst
        · simp [hiR, hAvail]
        · have hnotpos : ¬ 0 < supply inst R := by
            intro hpos
            exact hAvail ((mem_availableTypes_iff inst R).mpr hpos)
          have hzero : supply inst R = 0 := Nat.eq_zero_of_not_pos hnotpos
          simp [hiR, hAvail, hzero]
      · simp [hiR]
    rw [hcomm]
    exact_mod_cast hreal

theorem typeIntegrallyFeasible_of_utility_le_degree_sub_one
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hcountpos : 0 < availableTypeCount inst)
    (hsize : availableTypeCount inst - 1 ≤ k)
    (hu : ∀ i : V, u i ≤ ((voterTypeDegree inst i - 1 : ℕ) : ℤ)) :
    TypeIntegrallyFeasibleUtility inst u := by
  rcases Finset.card_pos.mp hcountpos with ⟨Rdrop, hRdrop⟩
  refine ⟨fun R => if R ∈ availableTypes inst ∧ R ≠ Rdrop then 1 else 0, ?_, ?_, ?_⟩
  · intro R
    by_cases hR : 0 < supply inst R ∧ R ≠ Rdrop
    · have hsupplypos : 0 < supply inst R := hR.1
      have hsupply_one_le : 1 ≤ supply inst R := by omega
      simp [hR, (mem_availableTypes_iff inst R).mpr hsupplypos, hsupply_one_le]
    · simp [hR]
  · unfold typeCommitteeSize
    calc
      (∑ R : Finset V,
          (fun R => if R ∈ availableTypes inst ∧ R ≠ Rdrop then 1 else 0) R)
          = ((availableTypes inst).erase Rdrop).card := by
            rw [← Finset.sum_filter]
            norm_num
            have hsets :
                (Finset.univ.filter fun R : Finset V =>
                    0 < supply inst R ∧ R ≠ Rdrop) =
                  (availableTypes inst).erase Rdrop := by
              ext R
              simp [availableTypes, and_comm]
            exact congrArg Finset.card hsets
      _ = (availableTypes inst).card - 1 := by
            rw [Finset.card_erase_of_mem hRdrop]
      _ ≤ k := by
            simpa [availableTypeCount] using hsize
  · intro i
    have hutility_card :
        typeCommitteeUtility
            (fun R => if R ∈ availableTypes inst ∧ R ≠ Rdrop then 1 else 0) i =
          (((availableTypes inst).filter fun R => i ∈ R).erase Rdrop).card := by
      unfold typeCommitteeUtility
      rw [← Finset.sum_filter]
      norm_num
      have hsets :
          ((Finset.univ.filter fun R : Finset V => i ∈ R).filter fun R =>
              0 < supply inst R ∧ R ≠ Rdrop) =
            (((availableTypes inst).filter fun R => i ∈ R).erase Rdrop) := by
        ext R
        simp [availableTypes, and_comm, and_left_comm]
      exact congrArg Finset.card hsets
    rw [hutility_card]
    by_cases hi : i ∈ Rdrop
    · have hmem : Rdrop ∈ (availableTypes inst).filter fun R => i ∈ R := by
        simp [hRdrop, hi]
      rw [Finset.card_erase_of_mem hmem]
      exact hu i
    · have hnotmem : Rdrop ∉ (availableTypes inst).filter fun R => i ∈ R := by
        simp [hi]
      rw [Finset.erase_eq_of_notMem hnotmem]
      exact le_trans (hu i) (by
        exact_mod_cast Nat.sub_le (voterTypeDegree inst i) 1)

theorem typeIntegrallyFeasible_of_drop_types
    (inst : ABCInstance V C k) (u : V → ℤ) (D : Finset (Finset V))
    (hDsub : D ⊆ availableTypes inst)
    (hsize : availableTypeCount inst - D.card ≤ k)
    (hu : ∀ i : V,
      u i ≤ ((voterTypeDegree inst i - (D.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    TypeIntegrallyFeasibleUtility inst u := by
  refine ⟨fun R => if R ∈ availableTypes inst ∧ R ∉ D then 1 else 0, ?_, ?_, ?_⟩
  · intro R
    by_cases hR : 0 < supply inst R ∧ R ∉ D
    · have hsupplypos : 0 < supply inst R := hR.1
      have hsupply_one_le : 1 ≤ supply inst R := by omega
      simp [hR, (mem_availableTypes_iff inst R).mpr hsupplypos, hsupply_one_le]
    · simp [hR]
  · unfold typeCommitteeSize
    calc
      (∑ R : Finset V,
          (fun R => if R ∈ availableTypes inst ∧ R ∉ D then 1 else 0) R)
          = ((availableTypes inst) \ D).card := by
            rw [← Finset.sum_filter]
            norm_num
            have hsets :
                (Finset.univ.filter fun R : Finset V =>
                    0 < supply inst R ∧ R ∉ D) =
                  (availableTypes inst) \ D := by
              ext R
              simp [availableTypes, and_comm]
            exact congrArg Finset.card hsets
      _ = (availableTypes inst).card - D.card := by
            rw [Finset.card_sdiff_of_subset hDsub]
      _ ≤ k := by
            simpa [availableTypeCount] using hsize
  · intro i
    have hDsub_filter :
        (D.filter fun R => i ∈ R) ⊆ ((availableTypes inst).filter fun R => i ∈ R) := by
      intro R hR
      have hRD : R ∈ D := (Finset.mem_filter.mp hR).1
      have hiR : i ∈ R := (Finset.mem_filter.mp hR).2
      simp [hDsub hRD, hiR]
    have hutility_card :
        typeCommitteeUtility
            (fun R => if R ∈ availableTypes inst ∧ R ∉ D then 1 else 0) i =
          (((availableTypes inst).filter fun R => i ∈ R) \ (D.filter fun R => i ∈ R)).card := by
      unfold typeCommitteeUtility
      rw [← Finset.sum_filter]
      norm_num
      have hsets :
          ((Finset.univ.filter fun R : Finset V => i ∈ R).filter fun R =>
              0 < supply inst R ∧ R ∉ D) =
            (((availableTypes inst).filter fun R => i ∈ R) \ (D.filter fun R => i ∈ R)) := by
        ext R
        by_cases hiR : i ∈ R <;> simp [availableTypes, hiR, and_comm, and_left_comm]
      exact congrArg Finset.card hsets
    rw [hutility_card]
    rw [Finset.card_sdiff_of_subset hDsub_filter]
    exact hu i

theorem typeIntegrallyFeasible_of_selected_types
    (inst : ABCInstance V C k) (u : V → ℤ) (S : Finset (Finset V))
    (hSsub : S ⊆ availableTypes inst)
    (hsize : S.card ≤ k)
    (hu : ∀ i : V, u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    TypeIntegrallyFeasibleUtility inst u := by
  refine ⟨fun R => if R ∈ S then 1 else 0, ?_, ?_, ?_⟩
  · intro R
    by_cases hR : R ∈ S
    · have hAvail : R ∈ availableTypes inst := hSsub hR
      have hsupplypos : 0 < supply inst R := (mem_availableTypes_iff inst R).mp hAvail
      have hsupply_one_le : 1 ≤ supply inst R := by omega
      simp [hR, hsupply_one_le]
    · simp [hR]
  · unfold typeCommitteeSize
    calc
      (∑ R : Finset V, (fun R => if R ∈ S then 1 else 0) R) = S.card := by
        rw [← Finset.sum_filter]
        norm_num
      _ ≤ k := hsize
  · intro i
    have hutility_card :
        typeCommitteeUtility (fun R => if R ∈ S then 1 else 0) i =
          (S.filter fun R => i ∈ R).card := by
      unfold typeCommitteeUtility
      rw [← Finset.sum_filter]
      norm_num
      have hsets :
          (Finset.univ.filter fun R : Finset V => i ∈ R).filter (fun R => R ∈ S) =
            S.filter fun R => i ∈ R := by
        ext R
        simp [and_comm]
      exact congrArg Finset.card hsets
    rw [hutility_card]
    exact hu i

theorem exists_selected_certificate_of_typeIntegrallyFeasible_zeroOne
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hone : IsZeroOneSupply inst)
    (hint : TypeIntegrallyFeasibleUtility inst u) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  rcases hint with ⟨z, hzcap, hzsize, hzu⟩
  let S : Finset (Finset V) := Finset.univ.filter fun R => z R = 1
  refine ⟨S, ?_, ?_, ?_⟩
  · intro R hR
    have hzR : z R = 1 := by simpa [S] using (Finset.mem_filter.mp hR).2
    have hpos : 0 < supply inst R := by
      have hzle := hzcap R
      omega
    exact (mem_availableTypes_iff inst R).mpr hpos
  · have hsize_eq : S.card = typeCommitteeSize z := by
      unfold S typeCommitteeSize
      calc
        (Finset.univ.filter (fun R : Finset V => z R = 1)).card =
            ∑ R : Finset V, if z R = 1 then 1 else 0 := by
              rw [Finset.card_eq_sum_ones]
              rw [Finset.sum_filter]
        _ = ∑ R : Finset V, z R := by
              apply Finset.sum_congr rfl
              intro R _
              have hzle := hzcap R
              have hzle_one : z R ≤ 1 := by
                by_cases hAvail : R ∈ availableTypes inst
                · exact le_trans hzle (hone R)
                · have hsupply0 : supply inst R = 0 := by
                    have hnotpos : ¬ 0 < supply inst R := by simpa using hAvail
                    exact Nat.eq_zero_of_not_pos hnotpos
                  omega
              interval_cases z R <;> simp
    rw [hsize_eq]
    exact hzsize
  · intro i
    have hutility_eq : (S.filter fun R => i ∈ R).card = typeCommitteeUtility z i := by
      unfold S typeCommitteeUtility
      calc
        ((Finset.univ.filter fun R : Finset V => z R = 1).filter fun R => i ∈ R).card =
            ∑ R : Finset V, if z R = 1 ∧ i ∈ R then 1 else 0 := by
              rw [Finset.card_eq_sum_ones]
              rw [Finset.sum_filter]
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro R _
              by_cases hzR : z R = 1 <;> by_cases hiR : i ∈ R <;> simp [hzR, hiR]
        _ = ∑ R : Finset V, if i ∈ R then z R else 0 := by
              apply Finset.sum_congr rfl
              intro R _
              have hzle := hzcap R
              have hzle_one : z R ≤ 1 := by
                by_cases hAvail : R ∈ availableTypes inst
                · exact le_trans hzle (hone R)
                · have hsupply0 : supply inst R = 0 := by
                    have hnotpos : ¬ 0 < supply inst R := by simpa using hAvail
                    exact Nat.eq_zero_of_not_pos hnotpos
                  omega
              interval_cases z R <;> by_cases hiR : i ∈ R <;> simp [hiR]
    rw [hutility_eq]
    exact hzu i

lemma exists_selected_certificate_of_two_cover
    (inst : ABCInstance V C k) (u : V → ℤ) (R S : Finset V)
    (hk : 2 ≤ k)
    (hR : R ∈ availableTypes inst) (hS : S ∈ availableTypes inst)
    (hcover : ∀ i : V, i ∈ R ∨ i ∈ S)
    (hu_one : ∀ i : V, u i ≤ 1) :
    ∃ T : Finset (Finset V),
      T ⊆ availableTypes inst ∧ T.card ≤ k ∧
      ∀ i : V, u i ≤ (((T.filter fun A => i ∈ A).card : ℕ) : ℤ) := by
  refine ⟨{R, S}, ?_, ?_, ?_⟩
  · intro A hA
    simp at hA
    rcases hA with hA | hA
    · simpa [hA] using hR
    · simpa [hA] using hS
  · by_cases hEq : R = S
    · simp [hEq]
      omega
    · simp [hEq]
      omega
  · intro i
    have hpos : 0 < (({R, S} : Finset (Finset V)).filter fun A => i ∈ A).card := by
      rcases hcover i with hiR | hiS
      · exact Finset.card_pos.mpr ⟨R, by simp [hiR]⟩
      · exact Finset.card_pos.mpr ⟨S, by simp [hiS]⟩
    have hone :
        (1 : ℤ) ≤ (((({R, S} : Finset (Finset V)).filter fun A => i ∈ A).card : ℕ) : ℤ) := by
      exact_mod_cast hpos
    exact le_trans (hu_one i) hone

lemma exists_selected_certificate_of_two_cover_high_voters
    (inst : ABCInstance V C k) (u : V → ℤ) (R S : Finset V)
    (hk : 2 ≤ k)
    (hR : R ∈ availableTypes inst) (hS : S ∈ availableTypes inst)
    (hRS : R ≠ S)
    (hcover : ∀ i : V, i ∈ R ∨ i ∈ S)
    (hu_two : ∀ i : V, u i ≤ 2)
    (hhigh : ∀ i : V, 1 < u i → i ∈ R ∧ i ∈ S) :
    ∃ T : Finset (Finset V),
      T ⊆ availableTypes inst ∧ T.card ≤ k ∧
      ∀ i : V, u i ≤ (((T.filter fun A => i ∈ A).card : ℕ) : ℤ) := by
  refine ⟨{R, S}, ?_, ?_, ?_⟩
  · intro A hA
    simp at hA
    rcases hA with hA | hA
    · simpa [hA] using hR
    · simpa [hA] using hS
  · simp [hRS]
    omega
  · intro i
    by_cases hui_one : u i ≤ 1
    · have hpos : 0 < (({R, S} : Finset (Finset V)).filter fun A => i ∈ A).card := by
        rcases hcover i with hiR | hiS
        · exact Finset.card_pos.mpr ⟨R, by simp [hiR]⟩
        · exact Finset.card_pos.mpr ⟨S, by simp [hiS]⟩
      have hone :
          (1 : ℤ) ≤ (((({R, S} : Finset (Finset V)).filter fun A => i ∈ A).card : ℕ) : ℤ) := by
        exact_mod_cast hpos
      exact le_trans hui_one hone
    · have hui_high : 1 < u i := by omega
      rcases hhigh i hui_high with ⟨hiR, hiS⟩
      have hfilter :
          (({R, S} : Finset (Finset V)).filter fun A => i ∈ A) = {R, S} := by
        ext A
        constructor
        · intro hA
          exact (Finset.mem_filter.mp hA).1
        · intro hA
          exact Finset.mem_filter.mpr ⟨hA, by
            simp at hA
            rcases hA with rfl | rfl
            · exact hiR
            · exact hiS⟩
      rw [hfilter]
      simp [hRS]
      exact hu_two i

lemma pair_filter_card_le_one_of_disjoint
    (R S : Finset V) (hne : R ≠ S) (hdisj : Disjoint R S) (i : V) :
    (({R, S} : Finset (Finset V)).filter fun A => i ∈ A).card ≤ 1 := by
  by_cases hiR : i ∈ R
  · have hiS : i ∉ S := by
      exact fun hiS => (Finset.disjoint_left.mp hdisj hiR hiS)
    calc
      (({R, S} : Finset (Finset V)).filter fun A => i ∈ A).card =
          ({R} : Finset (Finset V)).card := by
        congr 1
        ext A
        by_cases hAR : A = R
        · subst A
          simp [hiR]
        · by_cases hAS : A = S
          · subst A
            simp [hiS, hne.symm]
          · simp [hAR, hAS]
      _ ≤ 1 := by simp
  · by_cases hiS : i ∈ S
    · calc
        (({R, S} : Finset (Finset V)).filter fun A => i ∈ A).card =
            ({S} : Finset (Finset V)).card := by
          congr 1
          ext A
          by_cases hAR : A = R
          · subst A
            simp [hiR, hne]
          · by_cases hAS : A = S
            · subst A
              simp [hiS]
            · simp [hAR, hAS]
        _ ≤ 1 := by simp
    · calc
        (({R, S} : Finset (Finset V)).filter fun A => i ∈ A).card =
            (∅ : Finset (Finset V)).card := by
          congr 1
          ext A
          by_cases hAR : A = R
          · subst A
            simp [hiR]
          · by_cases hAS : A = S
            · subst A
              simp [hiS]
            · simp [hAR, hAS]
        _ ≤ 1 := by simp

lemma exists_selected_certificate_of_disjoint_drop_pair
    (inst : ABCInstance V C k) (u : V → ℤ) (R S : Finset V)
    (hR : R ∈ availableTypes inst) (hS : S ∈ availableTypes inst)
    (hne : R ≠ S)
    (hdisj : Disjoint R S)
    (hsize : availableTypeCount inst - 2 ≤ k)
    (hu_degree : ∀ i : V, u i ≤ ((voterTypeDegree inst i - 1 : ℕ) : ℤ)) :
    ∃ T : Finset (Finset V),
      T ⊆ availableTypes inst ∧ T.card ≤ k ∧
      ∀ i : V, u i ≤ (((T.filter fun A => i ∈ A).card : ℕ) : ℤ) := by
  let D : Finset (Finset V) := {R, S}
  have hDsub : D ⊆ availableTypes inst := by
    intro A hA
    simp [D] at hA
    rcases hA with hA | hA
    · simpa [hA] using hR
    · simpa [hA] using hS
  refine ⟨availableTypes inst \ D, ?_, ?_, ?_⟩
  · intro A hA
    exact (Finset.mem_sdiff.mp hA).1
  · have hDcard : D.card = 2 := by simp [D, hne]
    rw [Finset.card_sdiff_of_subset hDsub, hDcard]
    exact hsize
  · intro i
    have hcardle : (D.filter fun A => i ∈ A).card ≤ 1 := by
      simpa [D] using pair_filter_card_le_one_of_disjoint R S hne hdisj i
    have htarget :
        u i ≤ ((voterTypeDegree inst i - (D.filter fun A => i ∈ A).card : ℕ) : ℤ) := by
      exact le_trans (hu_degree i)
        (by
          exact_mod_cast
            (by
              omega :
                voterTypeDegree inst i - 1 ≤
                  voterTypeDegree inst i - (D.filter fun A => i ∈ A).card))
    convert htarget using 1
    unfold voterTypeDegree
    have hDsub_filter :
        (D.filter fun A => i ∈ A) ⊆ ((availableTypes inst).filter fun A => i ∈ A) := by
      intro A hA
      have hAD : A ∈ D := (Finset.mem_filter.mp hA).1
      have hiA : i ∈ A := (Finset.mem_filter.mp hA).2
      simp [hDsub hAD, hiA]
    have hsets :
        ((availableTypes inst \ D).filter fun A => i ∈ A) =
          ((availableTypes inst).filter fun A => i ∈ A) \ (D.filter fun A => i ∈ A) := by
      ext A
      by_cases hiA : i ∈ A <;> simp [hiA, and_comm]
    rw [hsets, Finset.card_sdiff_of_subset hDsub_filter]

theorem typeIntegralizable_of_weights_lt_one_availableTypeCount_sub_one_le_k
    (inst : ABCInstance V C k)
    (hcountpos : 0 < availableTypeCount inst)
    (hsize : availableTypeCount inst - 1 ≤ k)
    (hxlt_all : ∀ u : V → ℤ,
      (∀ i : V, 0 ≤ u i) →
      TypeFractionallyFeasibleUtility inst u →
      ∀ x : TypeFractionalCommittee V,
        IsTypeFractionalFeasibleTotal inst x →
        (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) →
        ∀ R : Finset V, R ∈ availableTypes inst → x R < 1) :
    TypeIntegralizable inst := by
  intro u hunonneg hfrac
  exact typeIntegrallyFeasible_of_utility_le_degree_sub_one inst u hcountpos hsize
    (utility_le_degree_sub_one_of_weights_lt_one inst u hunonneg hfrac
      (hxlt_all u hunonneg hfrac))

lemma exists_available_weight_ge_one_of_not_weights_lt_one
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hnot : ¬ ∀ x : TypeFractionalCommittee V,
      IsTypeFractionalFeasibleTotal inst x →
      (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) →
      ∀ R : Finset V, R ∈ availableTypes inst → x R < 1) :
    ∃ x : TypeFractionalCommittee V,
      IsTypeFractionalFeasibleTotal inst x ∧
      (∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) ∧
      ∃ R : Finset V, R ∈ availableTypes inst ∧ 1 ≤ x R := by
  push_neg at hnot
  rcases hnot with ⟨x, hxfeas, hxu, R, hR, hxRge⟩
  exact ⟨x, hxfeas, hxu, R, hR, hxRge⟩

lemma strict_weight_on_available_of_no_big_no_zero
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hbig : ¬ ∃ R : Finset V, R ∈ availableTypes inst ∧ 1 ≤ x R)
    (hzeroAvail : ¬ ∃ R : Finset V, R ∈ availableTypes inst ∧ x R = 0) :
    ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1 := by
  intro R hR
  constructor
  · have hxnonneg : 0 ≤ x R := (hxfeas.1 R).1
    have hxne : x R ≠ 0 := by
      intro hxzero
      exact hzeroAvail ⟨R, hR, hxzero⟩
    exact lt_of_le_of_ne hxnonneg (Ne.symm hxne)
  · have hnot : ¬ 1 ≤ x R := by
      intro hxge
      exact hbig ⟨R, hR, hxge⟩
    exact not_le.mp hnot

lemma availableTypeCount_eq_totalSupply_of_zeroOneSupply
    (inst : ABCInstance V C k)
    (hone : IsZeroOneSupply inst) :
    availableTypeCount inst = ∑ R : Finset V, supply inst R := by
  exact (sum_supply_eq_availableTypeCount_of_zeroOneSupply inst hone).symm

lemma utility_le_degree_sub_one_of_strict_witness
    (inst : ABCInstance V C k) (u : V → ℤ) (x : TypeFractionalCommittee V)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1) :
    ∀ i : V, u i ≤ ((voterTypeDegree inst i - 1 : ℕ) : ℤ) := by
  intro i
  by_cases hui0 : u i = 0
  · rw [hui0]
    exact Int.natCast_nonneg _
  · have hui_pos : 0 < u i := lt_of_le_of_ne (hunonneg i) (Ne.symm hui0)
    have hdegpos : 0 < voterTypeDegree inst i :=
      voterTypeDegree_pos_of_fractionalUtility_pos inst x i hxfeas
        (lt_of_lt_of_le (by exact_mod_cast hui_pos) (hxu i))
    have hlt : (u i : ℝ) < (voterTypeDegree inst i : ℝ) :=
      lt_of_le_of_lt (hxu i)
        (typeFractionalUtility_lt_voterTypeDegree_of_weights_lt_one inst x i hxfeas
          (fun R hR => (hxstrict R hR).2) hdegpos)
    have hint_lt : u i < (voterTypeDegree inst i : ℤ) := by
      exact_mod_cast hlt
    have hdeg_sub :
        (voterTypeDegree inst i : ℤ) - 1 =
          ((voterTypeDegree inst i - 1 : ℕ) : ℤ) := by
      omega
    rw [← hdeg_sub]
    omega

end ABCVoting.Existence.CoreFewVoters
