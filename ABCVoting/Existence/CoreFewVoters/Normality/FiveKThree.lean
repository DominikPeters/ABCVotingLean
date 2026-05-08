import ABCVoting.Existence.CoreFewVoters.Normality.FourVoters

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-- Voters whose utility lower bound is at the paper's maximal `deg(i) - 1` level. -/
def maximalUtilityVoters (inst : ABCInstance V C k) (u : V → ℤ) : Finset V :=
  Finset.univ.filter fun i => ((voterTypeDegree inst i - 1 : ℕ) : ℤ) ≤ u i

theorem low_degree_voter_not_mem_maximalUtilityVoters
    (inst : ABCInstance V C k) (u : V → ℤ) (i0 : V)
    (hbelow : u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ)) :
    i0 ∉ maximalUtilityVoters inst u := by
  simp [maximalUtilityVoters]
  exact hbelow

theorem maximalUtilityVoters_card_le_four_of_low_degree
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hV : Fintype.card V = 5)
    (i0 : V)
    (hbelow : u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ)) :
    (maximalUtilityVoters inst u).card ≤ 4 := by
  have hnot : i0 ∉ maximalUtilityVoters inst u :=
    low_degree_voter_not_mem_maximalUtilityVoters inst u i0 hbelow
  have hsub : maximalUtilityVoters inst u ⊆ (Finset.univ : Finset V) := by
    intro i hi
    simp
  have hlt : (maximalUtilityVoters inst u).card < Fintype.card V := by
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, by
      intro hEq
      have : i0 ∈ maximalUtilityVoters inst u := by simpa [hEq]
      exact hnot this⟩)
  omega

theorem maximalUtilityVoterSubtype_card_le_four_of_low_degree
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hV : Fintype.card V = 5)
    (i0 : V)
    (hbelow : u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ)) :
    Fintype.card {i : V // i ∈ maximalUtilityVoters inst u} ≤ 4 := by
  rw [Fintype.card_subtype]
  simpa using maximalUtilityVoters_card_le_four_of_low_degree inst u hV i0 hbelow

/-- The instance restricted to the maximal-utility voters `N⁺`. -/
abbrev maximalUtilityVoterInstance (inst : ABCInstance V C k) (u : V → ℤ) :
    ABCInstance (Agenda V (maximalUtilityVoters inst u)) C k :=
  restrictVoterFinsetInstance inst (maximalUtilityVoters inst u)

lemma candidateType_maximalUtilityVoterInstance
    (inst : ABCInstance V C k) (u : V → ℤ) (c : C) :
    candidateType (maximalUtilityVoterInstance inst u) c =
      restrictVoterType (fun i => i ∈ maximalUtilityVoters inst u)
        (candidateType inst c) := by
  ext i
  simp [candidateType, maximalUtilityVoterInstance, restrictVoterFinsetInstance, restrictVoterType]

theorem typeFractionallyFeasible_maximalUtilityVoterInstance
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) :
    TypeFractionallyFeasibleUtility
      (maximalUtilityVoterInstance inst u) (fun i => u i.1) := by
  exact
    typeFractionallyFeasible_restrictVoterFinsetInstance
      inst u x (maximalUtilityVoters inst u) hxfeas hxu

theorem selected_certificate_lift_from_maximalUtilityVoterInstance_integral
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hone : IsZeroOneSupply inst)
    (hint_feasible : TypeIntegrallyFeasibleUtility
      (maximalUtilityVoterInstance inst u) (fun i => u i.1)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V, i ∈ maximalUtilityVoters inst u →
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  classical
  rcases hint_feasible with ⟨z, hzcap, hzsize, hzu⟩
  rcases exists_candidate_committee_with_projected_type_counts
      inst (maximalUtilityVoters inst u) z hzcap with
    ⟨W, hWcard, hWcounts⟩
  refine exists_selected_certificate_on_voters_of_candidate_committee_zeroOne
    inst u (fun i => i ∈ maximalUtilityVoters inst u) hone W ?_ ?_
  · rw [hWcard]
    exact hzsize
  · intro i hi
    have hcard :=
      card_filter_projected_candidateType_mem_eq_typeCommitteeUtility
        inst (maximalUtilityVoters inst u) z W hWcounts
        (⟨i, hi⟩ : Agenda V (maximalUtilityVoters inst u))
    rw [hcard]
    exact hzu ⟨i, hi⟩

theorem exists_selected_certificate_on_maximalUtilityVoters_card_five_k_three_of_integralizable_restrict
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hcount5 : availableTypeCount inst = 5)
    (hNcard : (maximalUtilityVoters inst u).card ≤ 4)
    (hint : TypeIntegralizable
      (maximalUtilityVoterInstance inst u)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V, i ∈ maximalUtilityVoters inst u →
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  have hfrac :
      TypeFractionallyFeasibleUtility
        (maximalUtilityVoterInstance inst u) (fun i => u i.1) :=
    typeFractionallyFeasible_maximalUtilityVoterInstance inst u x hxfeas hxu
  have hnonneg : ∀ i : Agenda V (maximalUtilityVoters inst u), 0 ≤ u i.1 := by
    intro i
    exact hunonneg i.1
  have hint_feasible :
      TypeIntegrallyFeasibleUtility
        (maximalUtilityVoterInstance inst u) (fun i => u i.1) :=
    hint (fun i => u i.1) hnonneg hfrac
  exact
    selected_certificate_lift_from_maximalUtilityVoterInstance_integral
      inst u hone hint_feasible

theorem typeIntegralizable_maximalUtilityVoterInstance_card_five_k_three
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hcount5 : availableTypeCount inst = 5)
    (hNcard : (maximalUtilityVoters inst u).card ≤ 4) :
    TypeIntegralizable (maximalUtilityVoterInstance inst u) := by
  exact
    typeIntegralizable_restrictVoterFinsetInstance_of_card_voters_le_five_nested
      inst (maximalUtilityVoters inst u) hNcard

theorem exists_selected_certificate_on_maximalUtilityVoters_card_five_k_three
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hcount5 : availableTypeCount inst = 5)
    (hNcard : (maximalUtilityVoters inst u).card ≤ 4) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V, i ∈ maximalUtilityVoters inst u →
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  have hint : TypeIntegralizable (maximalUtilityVoterInstance inst u) :=
    typeIntegralizable_maximalUtilityVoterInstance_card_five_k_three
      inst u x hk3 hV hunonneg hxfeas hxu hone hxstrict hcount5 hNcard
  exact
    exists_selected_certificate_on_maximalUtilityVoters_card_five_k_three_of_integralizable_restrict
      inst u x hk3 hV hunonneg hxfeas hxu hone hxstrict hcount5 hNcard hint

theorem nonmaximalUtilityVoter_slack
    (inst : ABCInstance V C k) (u : V → ℤ) :
    ∀ i : V, i ∉ maximalUtilityVoters inst u →
      u i < ((voterTypeDegree inst i - 1 : ℕ) : ℤ) := by
  intro i hi
  have hnot : ¬ ((voterTypeDegree inst i - 1 : ℕ) : ℤ) ≤ u i := by
    simpa [maximalUtilityVoters] using hi
  exact not_le.mp hnot

lemma exists_availableTypes_superset_card_three
    (inst : ABCInstance V C k) (S : Finset (Finset V))
    (hcount5 : availableTypeCount inst = 5)
    (hSsub : S ⊆ availableTypes inst)
    (hSsize : S.card ≤ k)
    (hk3 : k = 3) :
    ∃ T : Finset (Finset V),
      S ⊆ T ∧ T ⊆ availableTypes inst ∧ T.card = 3 := by
  classical
  let A := availableTypes inst
  have hScard3 : S.card ≤ 3 := by omega
  have hAcard : A.card = 5 := by
    simpa [A, availableTypeCount] using hcount5
  have hinter : S ∩ A = S := by
    ext R
    constructor
    · intro hR
      exact (Finset.mem_inter.mp hR).1
    · intro hR
      exact Finset.mem_inter.mpr ⟨hR, hSsub hR⟩
  have hdiffcard : (A \ S).card = 5 - S.card := by
    rw [Finset.card_sdiff, hinter, hAcard]
  have hneed : 3 - S.card ≤ (A \ S).card := by
    rw [hdiffcard]
    omega
  rcases Finset.exists_subset_card_eq hneed with ⟨E, hEsub, hEcard⟩
  let T := S ∪ E
  refine ⟨T, ?_, ?_, ?_⟩
  · intro R hR
    exact Finset.mem_union.mpr (Or.inl hR)
  · intro R hR
    rcases Finset.mem_union.mp hR with hRS | hRE
    · exact hSsub hRS
    · exact (Finset.mem_sdiff.mp (hEsub hRE)).1
  · have hdisj : Disjoint S E := by
      rw [Finset.disjoint_left]
      intro R hRS hRE
      exact (Finset.mem_sdiff.mp (hEsub hRE)).2 hRS
    unfold T
    rw [Finset.card_union_of_disjoint hdisj, hEcard]
    omega

lemma voterTypeDegree_le_selected_three_add_two
    (inst : ABCInstance V C k) (T : Finset (Finset V))
    (hcount5 : availableTypeCount inst = 5)
    (hTsub : T ⊆ availableTypes inst)
    (hTcard : T.card = 3)
    (i : V) :
    voterTypeDegree inst i ≤ (T.filter fun R => i ∈ R).card + 2 := by
  classical
  let A := availableTypes inst
  let P : Finset V → Prop := fun R => i ∈ R
  have hAcard : A.card = 5 := by
    simpa [A, availableTypeCount] using hcount5
  have hinter : T ∩ A = T := by
    ext R
    constructor
    · intro hR
      exact (Finset.mem_inter.mp hR).1
    · intro hR
      exact Finset.mem_inter.mpr ⟨hR, hTsub hR⟩
  have hdiffcard : (A \ T).card = 2 := by
    rw [Finset.card_sdiff, hinter, hAcard, hTcard]
  have hsplit :
      A.filter P = (T.filter P) ∪ ((A \ T).filter P) := by
    ext R
    by_cases hRT : R ∈ T
    · have hRA : R ∈ A := hTsub hRT
      simp [P, hRT, hRA]
    · simp [P, hRT]
  have hdisj : Disjoint (T.filter P) ((A \ T).filter P) := by
    rw [Finset.disjoint_left]
    intro R hRT hRA
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hRA).1).2
      (Finset.mem_filter.mp hRT).1
  have hcard :
      (A.filter P).card =
        (T.filter P).card + ((A \ T).filter P).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have houtside_le : ((A \ T).filter P).card ≤ (A \ T).card :=
    Finset.card_filter_le _ _
  have hdegree :
      voterTypeDegree inst i =
        (T.filter fun R => i ∈ R).card + ((A \ T).filter P).card := by
    unfold voterTypeDegree
    simpa [A, P] using hcard
  omega

theorem selected_certificate_lift_from_maximalUtilityVoters_of_slack
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hcount5 : availableTypeCount inst = 5)
    (i0 : V)
    (hbelow : u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ))
    (hslack : ∀ i : V, i ∉ maximalUtilityVoters inst u →
      u i < ((voterTypeDegree inst i - 1 : ℕ) : ℤ))
    (hmax_cert : ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V, i ∈ maximalUtilityVoters inst u →
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  rcases hmax_cert with ⟨S, hSsub, hSsize, hSu⟩
  rcases exists_availableTypes_superset_card_three inst S hcount5 hSsub hSsize hk3 with
    ⟨T, hST, hTsub, hTcard⟩
  refine ⟨T, hTsub, ?_, ?_⟩
  · rw [hTcard]
    omega
  · intro i
    by_cases hiMax : i ∈ maximalUtilityVoters inst u
    · have hcardle :
          (S.filter fun R => i ∈ R).card ≤ (T.filter fun R => i ∈ R).card := by
        apply Finset.card_le_card
        intro R hR
        exact Finset.mem_filter.mpr
          ⟨hST (Finset.mem_filter.mp hR).1, (Finset.mem_filter.mp hR).2⟩
      exact le_trans (hSu i hiMax) (by exact_mod_cast hcardle)
    · have hdegree_le :=
        voterTypeDegree_le_selected_three_add_two inst T hcount5 hTsub hTcard i
      have hu_slack := hslack i hiMax
      have hu_nonneg := hunonneg i
      omega

theorem selected_certificate_lift_from_maximalUtilityVoters_card_five_k_three
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hcount5 : availableTypeCount inst = 5)
    (i0 : V)
    (hbelow : u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ))
    (hmax_cert : ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V, i ∈ maximalUtilityVoters inst u →
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  exact
    selected_certificate_lift_from_maximalUtilityVoters_of_slack
      inst u x hk3 hV hunonneg hxfeas hxu hone hxstrict hcount5
      i0 hbelow (nonmaximalUtilityVoter_slack inst u) hmax_cert

theorem selected_certificate_of_card_five_k_three_low_degree_voter
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hcount5 : availableTypeCount inst = 5)
    (i0 : V)
    (hbelow : u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  have hNcard : (maximalUtilityVoters inst u).card ≤ 4 :=
    maximalUtilityVoters_card_le_four_of_low_degree inst u hV i0 hbelow
  have hmax_cert :
      ∃ S : Finset (Finset V),
        S ⊆ availableTypes inst ∧
        S.card ≤ k ∧
        ∀ i : V, i ∈ maximalUtilityVoters inst u →
          u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) :=
    exists_selected_certificate_on_maximalUtilityVoters_card_five_k_three
      inst u x hk3 hV hunonneg hxfeas hxu hone hxstrict hcount5 hNcard
  exact
    selected_certificate_lift_from_maximalUtilityVoters_card_five_k_three
      inst u x hk3 hV hunonneg hxfeas hxu hone hxstrict hcount5 i0 hbelow hmax_cert

theorem residual_card_five_k_three_degree_sub_one_le_utility
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hcount5 : availableTypeCount inst = 5)
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ i : V, ((voterTypeDegree inst i - 1 : ℕ) : ℤ) ≤ u i := by
  intro i
  by_contra hnot
  have hbelow : u i < ((voterTypeDegree inst i - 1 : ℕ) : ℤ) := by
    exact lt_of_not_ge hnot
  exact hno_cert
    (selected_certificate_of_card_five_k_three_low_degree_voter
      inst u x hk3 hV hunonneg hxfeas hxu hone hxstrict hcount5 i hbelow)

theorem residual_card_five_k_three_degree_sub_one_le_utility_of_low_degree_certificates
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hcount5 : availableTypeCount inst = 5)
    (hlow :
      ∀ i0 : V,
        u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ) →
          ∃ S : Finset (Finset V),
            S ⊆ availableTypes inst ∧
            S.card ≤ k ∧
            ∀ i : V,
              u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ))
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ i : V, ((voterTypeDegree inst i - 1 : ℕ) : ℤ) ≤ u i := by
  intro i
  by_contra hnot
  have hbelow : u i < ((voterTypeDegree inst i - 1 : ℕ) : ℤ) := by
    exact lt_of_not_ge hnot
  exact hno_cert (hlow i hbelow)

theorem residual_card_five_k_three_all_maximal_of_integralizable_reductions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hdelete :
      ∀ i0 : V, u i0 = 0 → TypeIntegralizable (deleteVoterInstance inst i0))
    (hcount5 : availableTypeCount inst = 5)
    (hlow :
      ∀ i0 : V,
        u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ) →
          ∃ S : Finset (Finset V),
            S ⊆ availableTypes inst ∧
            S.card ≤ k ∧
            ∀ i : V,
              u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ))
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ i : V, u i = ((voterTypeDegree inst i - 1 : ℕ) : ℤ) := by
  have hlt :=
    residual_card_five_k_three_utility_lt_degree_of_integralizable_deletions
      inst u x hk3 hV hunonneg hxfeas hxu hone hxstrict hdelete hcount5 hno_cert
  have hge :=
    residual_card_five_k_three_degree_sub_one_le_utility_of_low_degree_certificates
      inst u x hk3 hV hunonneg hxfeas hxu hone hxstrict hcount5 hlow hno_cert
  intro i
  have hlt_i := hlt i
  have hge_i := hge i
  omega

theorem residual_card_five_k_three_pairwise_intersect
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hk3 : k = 3)
    (hcount5 : availableTypeCount inst = 5)
    (hmax : ∀ i : V, u i = ((voterTypeDegree inst i - 1 : ℕ) : ℤ))
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ ⦃R S : Finset V⦄,
      R ∈ availableTypes inst →
      S ∈ availableTypes inst →
      R ≠ S →
      ∃ i : V, i ∈ R ∧ i ∈ S := by
  intro R S hR hS hne
  by_contra hno_inter
  have hdisj : Disjoint R S := by
    rw [Finset.disjoint_left]
    intro i hiR hiS
    exact hno_inter ⟨i, hiR, hiS⟩
  have hsize : availableTypeCount inst - 2 ≤ k := by
    rw [hcount5, hk3]
  have hu_degree : ∀ i : V, u i ≤ ((voterTypeDegree inst i - 1 : ℕ) : ℤ) := by
    intro i
    rw [hmax i]
  exact hno_cert
    (exists_selected_certificate_of_disjoint_drop_pair inst u R S hR hS hne hdisj hsize hu_degree)

lemma residual_card_five_k_three_degree_le_three
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hcount5 : availableTypeCount inst = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hmax : ∀ i : V, u i = ((voterTypeDegree inst i - 1 : ℕ) : ℤ))
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ i : V, voterTypeDegree inst i ≤ 3 := by
  intro i
  by_contra hnot
  have hdeg_le : voterTypeDegree inst i ≤ 5 := by
    calc
      voterTypeDegree inst i ≤ availableTypeCount inst := voterTypeDegree_le_availableTypeCount inst i
      _ = 5 := hcount5
  have hdeg_cases : voterTypeDegree inst i = 4 ∨ voterTypeDegree inst i = 5 := by
    omega
  rcases hdeg_cases with hdeg4 | hdeg5
  · have hmissing : ∃ R : Finset V, R ∈ availableTypes inst ∧ i ∉ R := by
      by_contra hnone
      push_neg at hnone
      have hfilter :
          ((availableTypes inst).filter fun R => i ∈ R) = availableTypes inst := by
        ext R
        constructor
        · intro hR
          exact (Finset.mem_filter.mp hR).1
        · intro hR
          exact Finset.mem_filter.mpr ⟨hR, hnone R hR⟩
      have hdeg5 : voterTypeDegree inst i = 5 := by
        unfold voterTypeDegree
        rw [hfilter]
        simpa [availableTypeCount] using hcount5
      omega
    rcases hmissing with ⟨R, hR, hiR⟩
    have hutil_add_le :=
      typeFractionalUtility_add_weight_le_total_of_not_mem x i R (fun S => (hxfeas.1 S).1) hiR
    have htotal_le : ∑ S : Finset V, x S ≤ (3 : ℝ) := by
      simpa [hk3] using hxfeas.2
    have hxRpos : 0 < x R := (hxstrict R hR).1
    have hutil_lt_three : typeFractionalUtility x i < (3 : ℝ) := by
      linarith
    have hui_ge_three : (3 : ℝ) ≤ (u i : ℝ) := by
      rw [hmax i, hdeg4]
      norm_num
    have hui_le_util := hxu i
    linarith
  · have hutil_le_three : typeFractionalUtility x i ≤ (3 : ℝ) := by
      have hbudget := typeFractionalUtility_le_budget inst x i hxfeas
      simpa [hk3] using hbudget
    have hui_ge_four : (4 : ℝ) ≤ (u i : ℝ) := by
      rw [hmax i, hdeg5]
      norm_num
    have hui_le_util := hxu i
    linarith

lemma residual_card_five_k_three_degree_le_three_of_integralizable_deletions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hcount5 : availableTypeCount inst = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hdelete :
      ∀ i0 : V, u i0 = 0 → TypeIntegralizable (deleteVoterInstance inst i0))
    (hmax : ∀ i : V, u i = ((voterTypeDegree inst i - 1 : ℕ) : ℤ))
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ i : V, voterTypeDegree inst i ≤ 3 := by
  exact residual_card_five_k_three_degree_le_three
    inst u x hk3 hcount5 hunonneg hxfeas hxu hxstrict hmax hno_cert

lemma residual_card_five_k_three_available_card_eq_three
    (inst : ABCInstance V C k)
    (hV : Fintype.card V = 5)
    (hcount5 : availableTypeCount inst = 5)
    (hdegree_le_three : ∀ i : V, voterTypeDegree inst i ≤ 3)
    (hlarge_types : ∀ R : Finset V, R ∈ availableTypes inst → 3 ≤ R.card) :
    ∀ R : Finset V, R ∈ availableTypes inst → R.card = 3 := by
  intro R hR
  have hsum_deg_le : (∑ i : V, voterTypeDegree inst i) ≤ ∑ _i : V, 3 := by
    exact Finset.sum_le_sum (fun i _ => hdegree_le_three i)
  have hsum_card_le : (∑ T ∈ availableTypes inst, T.card) ≤ 15 := by
    have hsum := sum_voterTypeDegree_eq_sum_availableTypes_card inst
    rw [← hsum]
    calc
      (∑ i : V, voterTypeDegree inst i) ≤ ∑ _i : V, 3 := hsum_deg_le
      _ = 15 := by simp [hV]
  have hRle : R.card ≤ 3 := by
    by_contra hnot
    have hgt : 3 < R.card := by omega
    have hsum_ge : 16 ≤ ∑ T ∈ availableTypes inst, T.card := by
      have hsum_erase_ge : 3 * ((availableTypes inst).erase R).card ≤
          ∑ T ∈ (availableTypes inst).erase R, T.card := by
        calc
          3 * ((availableTypes inst).erase R).card =
              ∑ _T ∈ (availableTypes inst).erase R, 3 := by
            simp [mul_comm]
          _ ≤ ∑ T ∈ (availableTypes inst).erase R, T.card := by
            exact Finset.sum_le_sum
              (fun T hT => hlarge_types T (Finset.mem_of_mem_erase hT))
      have hsum_decomp : R.card + ∑ T ∈ (availableTypes inst).erase R, T.card =
          ∑ T ∈ availableTypes inst, T.card := by
        exact Finset.add_sum_erase (availableTypes inst) (fun T => T.card) hR
      calc
        16 ≤ R.card + 3 * ((availableTypes inst).erase R).card := by
          have hcard_avail : (availableTypes inst).card = 5 := by
            simpa [availableTypeCount] using hcount5
          have hcard_erase : ((availableTypes inst).erase R).card = 4 := by
            rw [Finset.card_erase_of_mem hR, hcard_avail]
          omega
        _ ≤ R.card + ∑ T ∈ (availableTypes inst).erase R, T.card := by
          exact Nat.add_le_add_left hsum_erase_ge _
        _ = ∑ T ∈ availableTypes inst, T.card := hsum_decomp
    omega
  exact le_antisymm hRle (hlarge_types R hR)

lemma residual_card_five_k_three_degree_eq_three
    (inst : ABCInstance V C k)
    (hV : Fintype.card V = 5)
    (hcount5 : availableTypeCount inst = 5)
    (hdegree_le_three : ∀ i : V, voterTypeDegree inst i ≤ 3)
    (hlarge_types : ∀ R : Finset V, R ∈ availableTypes inst → 3 ≤ R.card) :
    ∀ i : V, voterTypeDegree inst i = 3 := by
  intro i
  have hcard_eq_three :=
    residual_card_five_k_three_available_card_eq_three
      inst hV hcount5 hdegree_le_three hlarge_types
  have hsum_card : (∑ R ∈ availableTypes inst, R.card) = 15 := by
    calc
      (∑ R ∈ availableTypes inst, R.card) = ∑ _R ∈ availableTypes inst, 3 := by
        apply Finset.sum_congr rfl
        intro R hR
        rw [hcard_eq_three R hR]
      _ = 15 := by
        have hcard_avail : (availableTypes inst).card = 5 := by
          simpa [availableTypeCount] using hcount5
        simp [hcard_avail]
  have hsum_degree : (∑ j : V, voterTypeDegree inst j) = 15 := by
    rw [sum_voterTypeDegree_eq_sum_availableTypes_card inst, hsum_card]
  have hle := hdegree_le_three i
  by_contra hne
  have hlt : voterTypeDegree inst i < 3 := lt_of_le_of_ne hle hne
  have hsum_le : (∑ j : V, voterTypeDegree inst j) ≤ 14 := by
    have hsum_erase_le :
        ∑ j ∈ (Finset.univ.erase i), voterTypeDegree inst j ≤
          ∑ _j ∈ (Finset.univ.erase i), 3 := by
      exact Finset.sum_le_sum (fun j _ => hdegree_le_three j)
    have hdecomp :
        voterTypeDegree inst i + ∑ j ∈ (Finset.univ.erase i), voterTypeDegree inst j =
          ∑ j : V, voterTypeDegree inst j := by
      exact Finset.add_sum_erase Finset.univ (fun j => voterTypeDegree inst j)
        (Finset.mem_univ i)
    have hcard_erase : (Finset.univ.erase i : Finset V).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hV]
    have hconst : (∑ _j ∈ (Finset.univ.erase i), 3) = 12 := by
      simp [hcard_erase]
    omega
  omega

theorem residual_card_five_k_three_no_card_two_type
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hcount5 : availableTypeCount inst = 5)
    (hmax : ∀ i : V, u i = ((voterTypeDegree inst i - 1 : ℕ) : ℤ))
    (hanti : AvailableTypesAntichain inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hpair_intersect : ∀ ⦃R S : Finset V⦄,
      R ∈ availableTypes inst →
      S ∈ availableTypes inst →
      R ≠ S →
      ∃ i : V, i ∈ R ∧ i ∈ S)
    (hdegree_le_three : ∀ i : V, voterTypeDegree inst i ≤ 3)
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ R : Finset V, R ∈ availableTypes inst → R.card ≠ 2 := by
  intro R hR hRcard
  rcases Finset.card_eq_two.mp hRcard with ⟨a, b, hab, hReq⟩
  subst R
  have hmem_ab : ({a, b} : Finset V) ∈ availableTypes inst := hR
  have hother_card : ((availableTypes inst).erase ({a, b} : Finset V)).card = 4 := by
    have hcard_avail : (availableTypes inst).card = 5 := by
      simpa [availableTypeCount] using hcount5
    rw [Finset.card_erase_of_mem hmem_ab, hcard_avail]
  have hother_intersects :
      ∀ S ∈ (availableTypes inst).erase ({a, b} : Finset V), a ∈ S ∨ b ∈ S := by
    intro S hS
    have hSavail : S ∈ availableTypes inst := Finset.mem_of_mem_erase hS
    have hne : ({a, b} : Finset V) ≠ S := by
      exact (Finset.mem_erase.mp hS).1.symm
    rcases hpair_intersect hmem_ab hSavail hne with ⟨i, hiab, hiS⟩
    simp at hiab
    rcases hiab with rfl | rfl
    · exact Or.inl hiS
    · exact Or.inr hiS
  have hother_not_both :
      ∀ S ∈ (availableTypes inst).erase ({a, b} : Finset V), ¬ (a ∈ S ∧ b ∈ S) := by
    intro S hS hboth
    have hSavail : S ∈ availableTypes inst := Finset.mem_of_mem_erase hS
    have hne : ({a, b} : Finset V) ≠ S := by
      exact (Finset.mem_erase.mp hS).1.symm
    have hsubset : ({a, b} : Finset V) ⊆ S := by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl
      · exact hboth.1
      · exact hboth.2
    exact hne (hanti hmem_ab hSavail hsubset)
  let E : Finset (Finset V) := (availableTypes inst).erase ({a, b} : Finset V)
  let A : Finset (Finset V) := E.filter fun S => a ∈ S
  let B : Finset (Finset V) := E.filter fun S => b ∈ S
  have hEcard : E.card = 4 := hother_card
  have hE_union : E = A ∪ B := by
    ext S
    constructor
    · intro hS
      have hAB := hother_intersects S hS
      rcases hAB with haS | hbS
      · simp [A, B, hS, haS]
      · simp [A, B, hS, hbS]
    · intro hS
      simp [A, B] at hS
      rcases hS with hS | hS <;> exact hS.1
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    have hSE : S ∈ E := by
      simpa [A] using (Finset.mem_filter.mp hSA).1
    have haS : a ∈ S := (Finset.mem_filter.mp hSA).2
    have hbS : b ∈ S := (Finset.mem_filter.mp hSB).2
    exact hother_not_both S hSE ⟨haS, hbS⟩
  have hcard_sum : A.card + B.card = 4 := by
    rw [← hEcard, hE_union, Finset.card_union_of_disjoint hAB_disj]
  have hAcard_le : A.card ≤ 2 := by
    have hfilter_mem : ({a, b} : Finset V) ∈ (availableTypes inst).filter fun S => a ∈ S := by
      simp [hmem_ab]
    have hAeq : ((availableTypes inst).filter fun S => a ∈ S).erase ({a, b} : Finset V) = A := by
      ext S
      simp [A, E, and_assoc]
    have hAcard : A.card = voterTypeDegree inst a - 1 := by
      unfold voterTypeDegree
      rw [← hAeq, Finset.card_erase_of_mem hfilter_mem]
    rw [hAcard]
    have hdeg := hdegree_le_three a
    omega
  have hBcard_le : B.card ≤ 2 := by
    have hfilter_mem : ({a, b} : Finset V) ∈ (availableTypes inst).filter fun S => b ∈ S := by
      simp [hmem_ab]
    have hBeq : ((availableTypes inst).filter fun S => b ∈ S).erase ({a, b} : Finset V) = B := by
      ext S
      simp [B, E, and_assoc]
    have hBcard : B.card = voterTypeDegree inst b - 1 := by
      unfold voterTypeDegree
      rw [← hBeq, Finset.card_erase_of_mem hfilter_mem]
    rw [hBcard]
    have hdeg := hdegree_le_three b
    omega
  have hAcard : A.card = 2 := by omega
  have hBcard : B.card = 2 := by omega
  have hdeg_a : voterTypeDegree inst a = 3 := by
    have hfilter_mem : ({a, b} : Finset V) ∈ (availableTypes inst).filter fun S => a ∈ S := by
      simp [hmem_ab]
    have hAeq : ((availableTypes inst).filter fun S => a ∈ S).erase ({a, b} : Finset V) = A := by
      ext S
      simp [A, E, and_assoc]
    have hAcard_formula : A.card = voterTypeDegree inst a - 1 := by
      unfold voterTypeDegree
      rw [← hAeq, Finset.card_erase_of_mem hfilter_mem]
    omega
  have hdeg_b : voterTypeDegree inst b = 3 := by
    have hfilter_mem : ({a, b} : Finset V) ∈ (availableTypes inst).filter fun S => b ∈ S := by
      simp [hmem_ab]
    have hBeq : ((availableTypes inst).filter fun S => b ∈ S).erase ({a, b} : Finset V) = B := by
      ext S
      simp [B, E, and_assoc]
    have hBcard_formula : B.card = voterTypeDegree inst b - 1 := by
      unfold voterTypeDegree
      rw [← hBeq, Finset.card_erase_of_mem hfilter_mem]
    omega
  have hua : u a = 2 := by
    rw [hmax a, hdeg_a]
    norm_num
  have hub : u b = 2 := by
    rw [hmax b, hdeg_b]
    norm_num
  have hutility_lower : (4 : ℝ) ≤ typeFractionalUtility x a + typeFractionalUtility x b := by
    have hua_le := hxu a
    have hub_le := hxu b
    norm_num [hua, hub] at hua_le hub_le ⊢
    linarith
  have hterm_le : ∀ S : Finset V,
      (if a ∈ S then x S else 0) + (if b ∈ S then x S else 0) ≤
        (if S = ({a, b} : Finset V) then x S else 0) + x S := by
    intro S
    by_cases hSpair : S = ({a, b} : Finset V)
    · subst S
      simp
    · by_cases hSavail : S ∈ availableTypes inst
      · have hS_erase : S ∈ (availableTypes inst).erase ({a, b} : Finset V) := by
          simp [hSpair, hSavail]
        have hnotboth := hother_not_both S hS_erase
        by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
        · exact False.elim (hnotboth ⟨haS, hbS⟩)
        · simp [hSpair, haS, hbS]
        · simp [hSpair, haS, hbS]
        · simp [hSpair, haS, hbS, (hxfeas.1 S).1]
      · have hxS0 := typeFractional_eq_zero_of_not_available inst x S hxfeas hSavail
        simp [hSpair, hxS0]
  have hutility_upper_le : typeFractionalUtility x a + typeFractionalUtility x b ≤
      x ({a, b} : Finset V) + ∑ S : Finset V, x S := by
    unfold typeFractionalUtility
    rw [← Finset.sum_add_distrib]
    calc
      (∑ S : Finset V, ((if a ∈ S then x S else 0) + if b ∈ S then x S else 0))
          ≤ ∑ S : Finset V, ((if S = ({a, b} : Finset V) then x S else 0) + x S) := by
        exact Finset.sum_le_sum (fun S _ => hterm_le S)
      _ = (∑ S : Finset V, if S = ({a, b} : Finset V) then x S else 0) +
            ∑ S : Finset V, x S := by
        rw [Finset.sum_add_distrib]
      _ = x ({a, b} : Finset V) + ∑ S : Finset V, x S := by
        rw [Finset.sum_eq_single ({a, b} : Finset V)]
        · simp
        · intro S _ hne
          simp [hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
  have hutility_upper_lt : typeFractionalUtility x a + typeFractionalUtility x b < 4 := by
    have hxpair_lt : x ({a, b} : Finset V) < 1 :=
      (hxstrict ({a, b} : Finset V) hmem_ab).2
    have hsum_x_le : ∑ S : Finset V, x S ≤ 3 := by
      simpa [hk3] using hxfeas.2
    linarith
  linarith

theorem residual_card_five_k_three_no_pair_types
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hcount5 : availableTypeCount inst = 5)
    (hmax : ∀ i : V, u i = ((voterTypeDegree inst i - 1 : ℕ) : ℤ))
    (hanti : AvailableTypesAntichain inst)
    (hno_singletons : ∀ i : V, ({i} : Finset V) ∉ availableTypes inst)
    (hno_universal : (Finset.univ : Finset V) ∉ availableTypes inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hpair_intersect : ∀ ⦃R S : Finset V⦄,
      R ∈ availableTypes inst →
      S ∈ availableTypes inst →
      R ≠ S →
      ∃ i : V, i ∈ R ∧ i ∈ S)
    (hdegree_le_three : ∀ i : V, voterTypeDegree inst i ≤ 3)
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ R : Finset V, R ∈ availableTypes inst → 3 ≤ R.card := by
  intro R hR
  by_contra hnot
  have hle : R.card ≤ 2 := by omega
  interval_cases hcard : R.card
  · have hRempty : R = ∅ := Finset.card_eq_zero.mp hcard
    have hcard_avail : (availableTypes inst).card = 5 := by
      simpa [availableTypeCount] using hcount5
    have herase_nonempty : ((availableTypes inst).erase R).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hR, hcard_avail]
      norm_num
    rcases herase_nonempty with ⟨S, hS_erase⟩
    have hS : S ∈ availableTypes inst := Finset.mem_of_mem_erase hS_erase
    have hne : S ≠ R := (Finset.mem_erase.mp hS_erase).1
    rcases hpair_intersect hR hS (Ne.symm hne) with ⟨i, hiR, _hiS⟩
    simp [hRempty] at hiR
  · rcases Finset.card_eq_one.mp hcard with ⟨i, hRi⟩
    exact hno_singletons i (by simpa [hRi] using hR)
  · exact residual_card_five_k_three_no_card_two_type
      inst u x hk3 hV hxfeas hxu hcount5 hmax hanti hxstrict hpair_intersect
      hdegree_le_three hno_cert R hR hcard

theorem residual_card_five_k_three_total_count_contradiction
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hcount5 : availableTypeCount inst = 5)
    (hmax : ∀ i : V, u i = ((voterTypeDegree inst i - 1 : ℕ) : ℤ))
    (hdegree_le_three : ∀ i : V, voterTypeDegree inst i ≤ 3)
    (hlarge_types : ∀ R : Finset V, R ∈ availableTypes inst → 3 ≤ R.card) :
    False := by
  have hcard_eq_three :=
    residual_card_five_k_three_available_card_eq_three
      inst hV hcount5 hdegree_le_three hlarge_types
  have hdegree_eq_three :=
    residual_card_five_k_three_degree_eq_three
      inst hV hcount5 hdegree_le_three hlarge_types
  have hsum_u : (∑ i : V, (u i : ℝ)) = 10 := by
    calc
      (∑ i : V, (u i : ℝ)) = ∑ _i : V, (2 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        have hui : u i = 2 := by
          rw [hmax i, hdegree_eq_three i]
          norm_num
        norm_num [hui]
      _ = 10 := by
        simp [hV]
        norm_num
  have hsum_util_le : (∑ i : V, (u i : ℝ)) ≤ ∑ i : V, typeFractionalUtility x i :=
    sum_utility_lower_bound_le_fractional u x hxu
  have hsum_frac_le : (∑ i : V, typeFractionalUtility x i) ≤ 9 := by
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
      _ = ∑ R ∈ availableTypes inst, (3 : ℝ) * x R := by
        apply Finset.sum_congr rfl
        intro R hR
        rw [hcard_eq_three R hR]
        norm_num
      _ = 3 * ∑ R ∈ availableTypes inst, x R := by
        rw [← Finset.mul_sum]
      _ ≤ 9 := by
        have hsum_x_le : ∑ R ∈ availableTypes inst, x R ≤ 3 := by
          rw [← sum_typeFractional_eq_sum_availableTypes inst x hxfeas]
          simpa [hk3] using hxfeas.2
        nlinarith
  nlinarith

theorem residual_card_five_k_three_impossible_of_integralizable_reductions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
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
    (hlow :
      ∀ i0 : V,
        u i0 < ((voterTypeDegree inst i0 - 1 : ℕ) : ℤ) →
          ∃ S : Finset (Finset V),
            S ⊆ availableTypes inst ∧
            S.card ≤ k ∧
            ∀ i : V,
              u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ))
    (hsize : ¬ availableTypeCount inst - 1 ≤ k)
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    False := by
  have hk : 2 ≤ k := by omega
  have hcount_le_voters :=
    availableTypeCount_le_card_voters_of_strict_zeroOne_of_integralizable_boundary
      inst u x hxfeas hxu hone hunonneg hk hxstrict hzero_step hone_step hno_cert
  have hcount5 :=
    residual_card_five_k_three_count inst hk3 hV hcount_le_voters hsize
  have hanti : AvailableTypesAntichain inst :=
    availableTypes_antichain_of_strict_zeroOne_of_integralizable_boundary
      inst u x hxfeas hxu hone hunonneg hk hxstrict hzero_step hone_step hno_cert
  have hno_singletons : ∀ i : V, ({i} : Finset V) ∉ availableTypes inst :=
    no_singleton_availableType_of_residual_of_integralizable_deletions
      inst u x hunonneg hxfeas hxu hone hxstrict hanti hdelete hno_cert
  have hno_universal : (Finset.univ : Finset V) ∉ availableTypes inst :=
    no_universal_availableType_of_residual_of_integralizable_deletions
      inst u x (by omega) hunonneg hxfeas hxu hone hxstrict hanti hdelete hno_cert
  have hmax :=
    residual_card_five_k_three_all_maximal_of_integralizable_reductions
      inst u x hk3 hV hunonneg hxfeas hxu hone hxstrict hdelete hcount5 hlow hno_cert
  have hpair_intersect :=
    residual_card_five_k_three_pairwise_intersect inst u hk3 hcount5 hmax hno_cert
  have hdegree_le_three :=
    residual_card_five_k_three_degree_le_three_of_integralizable_deletions
      inst u x hk3 hcount5 hunonneg hxfeas hxu hone hxstrict hdelete hmax hno_cert
  have hlarge_types :=
    residual_card_five_k_three_no_pair_types
      inst u x hk3 hV hxfeas hxu hcount5 hmax hanti hno_singletons hno_universal hxstrict hpair_intersect
      hdegree_le_three hno_cert
  exact residual_card_five_k_three_total_count_contradiction
    inst u x hk3 hV hxfeas hxu hcount5 hmax hdegree_le_three hlarge_types

theorem exists_selected_certificate_strict_zeroOne_card_five_k_three_of_integralizable_reductions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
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
  have himpossible :=
    residual_card_five_k_three_impossible_of_integralizable_reductions
      inst u x hk3 hV hunonneg hxfeas hxu hone hxstrict hdelete
      hzero_step hone_step hlow hsize hno_cert
  exact False.elim himpossible

end ABCVoting.Existence.CoreFewVoters
