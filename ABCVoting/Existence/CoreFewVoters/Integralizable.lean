import ABCVoting.Existence.CoreFewVoters.BudgetCore

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-!
Integralizability and the fractional-to-integral rounding bridge.

The fractional side uses real witnesses. Integral utility lower bounds are
integer-valued so they can be obtained by flooring real fractional utilities.
-/

/-- An integer utility lower bound is feasible by a real fractional committee. -/
def FractionallyFeasibleUtility
    (inst : ABCInstance V C k) (u : V → ℤ) : Prop :=
  ∃ x : FractionalCommittee C,
    IsFractionalFeasibleTotal inst x ∧
    ∀ i : V, (u i : ℝ) ≤ fractionalUtility inst x i

/-- An integer utility lower bound is feasible by an integral candidate committee. -/
def IntegrallyFeasibleUtility
    (inst : ABCInstance V C k) (u : V → ℤ) : Prop :=
  ∃ W : Finset C,
    W ⊆ inst.candidates ∧
    W.card ≤ k ∧
    ∀ i : V, u i ≤ (inst.utility W i : ℤ)

/--
Integralizability: every nonnegative integer utility vector feasible
fractionally is feasible integrally.
-/
def Integralizable (inst : ABCInstance V C k) : Prop :=
  ∀ u : V → ℤ,
    (∀ i : V, 0 ≤ u i) →
    FractionallyFeasibleUtility inst u →
    IntegrallyFeasibleUtility inst u

/-- Type-level fractional feasibility of an integer utility lower bound. -/
def TypeFractionallyFeasibleUtility
    (inst : ABCInstance V C k) (u : V → ℤ) : Prop :=
  ∃ x : TypeFractionalCommittee V,
    IsTypeFractionalFeasibleTotal inst x ∧
    ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i

/-- Type-level integral feasibility of an integer utility lower bound. -/
def TypeIntegrallyFeasibleUtility
    (inst : ABCInstance V C k) (u : V → ℤ) : Prop :=
  ∃ z : TypeCommittee V,
    typeCommitteeWithinSupply inst z ∧
    typeCommitteeSize z ≤ k ∧
    ∀ i : V, u i ≤ (typeCommitteeUtility z i : ℤ)

/-- Type-level version of integralizability, used for the normality proof. -/
def TypeIntegralizable (inst : ABCInstance V C k) : Prop :=
  ∀ u : V → ℤ,
    (∀ i : V, 0 ≤ u i) →
    TypeFractionallyFeasibleUtility inst u →
    TypeIntegrallyFeasibleUtility inst u

/-- Type-level integralizability lifts to candidate-level integralizability. -/
theorem integralizable_of_type_integralizable
    (inst : ABCInstance V C k)
    (htype : TypeIntegralizable inst) :
    Integralizable inst := by
  intro u hunonneg hfrac
  rcases hfrac with ⟨x, hxfeas, hxu⟩
  have htypefrac : TypeFractionallyFeasibleUtility inst u := by
    refine ⟨toTypeFractional inst x, toTypeFractional_feasible inst x hxfeas, ?_⟩
    intro i
    rw [fractionalUtility_toTypeFractional]
    exact hxu i
  rcases htype u hunonneg htypefrac with ⟨z, hzcap, hzsize, hzu⟩
  rcases exists_committee_of_type_counts inst z hzcap with ⟨W, hW_sub, hW_counts⟩
  refine ⟨W, hW_sub, ?_, ?_⟩
  · have hcard : W.card = typeCommitteeSize z := by
      unfold typeCommitteeSize
      simp_rw [← hW_counts]
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    exact hcard.trans_le hzsize
  · intro i
    have hutil : inst.utility W i = typeCommitteeUtility z i := by
      unfold ABCInstance.utility typeCommitteeUtility
      simp_rw [← hW_counts]
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero]
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      apply congrArg Finset.card
      ext c
      simp [candidateType]
    rw [hutil]
    exact hzu i

/--
If a fractional-core committee's floored utility vector can be implemented by
an integral committee, then that integral committee lies in the budgeted core.
-/
theorem exists_budget_core_card_le_of_fractional_core_rounding
    (inst : ABCInstance V C k) (b : Budget V k)
    (x : FractionalCommittee C)
    (hxcore : IsInFractionalBudgetCore inst b x)
    (hround :
      ∃ W : Finset C,
        W ⊆ inst.candidates ∧
        W.card ≤ k ∧
        ∀ i : V, floorUtility inst x i ≤ (inst.utility W i : ℤ)) :
    ∃ W : Finset C,
      W ⊆ inst.candidates ∧ W.card ≤ k ∧ IsInBudgetCore inst b W := by
  rcases hround with ⟨W, hW_sub, hW_card, hW_util⟩
  refine ⟨W, hW_sub, hW_card, ?_⟩
  refine ⟨hW_sub, hW_card, ?_⟩
  intro S T hS_sub hT_sub hS_nonempty hT_budget
  by_contra hno
  push_neg at hno
  have hyfeas : IsFractionalFeasibleFor inst b S (indicatorCommittee T) :=
    indicatorCommittee_feasible_for inst b S T hT_sub hT_budget
  obtain ⟨i, hiS, hix⟩ :=
    hxcore.2 S (indicatorCommittee T) hS_sub hS_nonempty hyfeas
  have hTleFloor : (inst.utility T i : ℤ) ≤ floorUtility inst x i := by
    unfold floorUtility
    rw [indicatorCommittee_fractionalUtility] at hix
    exact Int.le_floor.mpr hix
  have hWT : (inst.utility T i : ℤ) ≤ (inst.utility W i : ℤ) :=
    le_trans hTleFloor (hW_util i)
  have hnat : inst.utility T i ≤ inst.utility W i := by
    exact_mod_cast hWT
  exact not_lt_of_ge hnat (hno i hiS)

/-- A budget-core committee of size at most `k` can be filled to size exactly `k`. -/
theorem exists_size_k_budget_core_of_card_le
    (inst : ABCInstance V C k) (b : Budget V k)
    (hcore :
      ∃ W : Finset C,
        W ⊆ inst.candidates ∧ W.card ≤ k ∧ IsInBudgetCore inst b W) :
    ∃ W : Finset C,
      W ⊆ inst.candidates ∧ W.card = k ∧ IsInBudgetCore inst b W := by
  rcases hcore with ⟨W, _hW_sub, hW_card, hW_core⟩
  obtain ⟨W', hWW', hW'_card⟩ :=
    Finset.exists_superset_card_eq (s := W) (n := k) hW_card inst.k_le_m
  have hW'_sub : W' ⊆ inst.candidates := by
    simp
  exact ⟨W', hW'_sub, hW'_card,
    IsInBudgetCore.mono_of_subset inst b hW_core hWW' hW'_sub (le_of_eq hW'_card)⟩

/--
Central bridge: fractional core existence plus integralizability yields an
integral budget-core committee of size exactly `k`.
-/
theorem exists_budget_core_of_integralizable
    (inst : ABCInstance V C k) (b : Budget V k)
    (hint : Integralizable inst) :
    ∃ W : Finset C,
      W ⊆ inst.candidates ∧ W.card = k ∧ IsInBudgetCore inst b W := by
  obtain ⟨x, hxcore⟩ := exists_fractional_budget_core inst b
  have hxf : IsFractionalFeasibleTotal inst x := by
    rcases hxcore.1 with ⟨hbounds, hsum⟩
    refine ⟨hbounds, ?_⟩
    have hsum' : (b.sum inst.voters : ℝ) = (k : ℝ) := by
      norm_num [Budget.sum, ABCInstance.voters, b.sum_amount]
    linarith
  have hnonneg : ∀ i : V, 0 ≤ floorUtility inst x i := by
    intro i
    unfold floorUtility
    apply Int.floor_nonneg.mpr
    unfold fractionalUtility
    exact Finset.sum_nonneg fun c hc => by
      by_cases hci : c ∈ inst.approves i <;> simp [hci, (hxf.1 c hc).1]
  have hfrac : FractionallyFeasibleUtility inst (floorUtility inst x) :=
    ⟨x, hxf, by intro i; exact Int.floor_le _⟩
  have hround := hint (floorUtility inst x) hnonneg hfrac
  exact exists_size_k_budget_core_of_card_le inst b
    (exists_budget_core_card_le_of_fractional_core_rounding inst b x hxcore hround)

end ABCVoting.Existence.CoreFewVoters
