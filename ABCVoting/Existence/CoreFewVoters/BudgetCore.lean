import ABCVoting.Existence.CoreFewVoters.Basic

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-!
Budgeted integral and fractional core notions local to the few-voters
core-existence development.
-/

/--
Budgeted integral core. A coalition `S` can deviate to an integral committee `T`
when `T` is affordable under the rational budget of `S`.
-/
def IsInBudgetCore
    (inst : ABCInstance V C k) (b : Budget V k) (W : Finset C) : Prop :=
  W ⊆ inst.candidates ∧
  W.card ≤ k ∧
  ∀ (S : Finset V) (T : Finset C),
    S ⊆ inst.voters →
    T ⊆ inst.candidates →
    S.Nonempty →
    (T.card : ℚ) ≤ b.sum S →
    ∃ i ∈ S, (W ∩ inst.approves i).card ≥ (T ∩ inst.approves i).card

/--
Fractional feasibility for a coalition. Candidate weights are real-valued, while
the coalition budget is rational and cast to `ℝ`.
-/
def IsFractionalFeasibleFor
    (inst : ABCInstance V C k) (b : Budget V k)
    (S : Finset V) (x : FractionalCommittee C) : Prop :=
  (∀ c ∈ inst.candidates, 0 ≤ x c ∧ x c ≤ 1) ∧
  ∑ c ∈ inst.candidates, x c ≤ (b.sum S : ℝ)

/--
Budgeted fractional core. No coalition has a feasible fractional deviation that
strictly improves every member's fractional utility.
-/
def IsInFractionalBudgetCore
    (inst : ABCInstance V C k) (b : Budget V k)
    (x : FractionalCommittee C) : Prop :=
  IsFractionalFeasibleFor inst b inst.voters x ∧
  ∀ (S : Finset V) (y : FractionalCommittee C),
    S ⊆ inst.voters →
    S.Nonempty →
    IsFractionalFeasibleFor inst b S y →
    ∃ i ∈ S, fractionalUtility inst x i ≥ fractionalUtility inst y i

/--
Fractional core existence is the external analytic input for this development.
The rest of this folder is intended to formalize the rounding and normality
arguments from this assumption.
-/
axiom exists_fractional_budget_core
    (inst : ABCInstance V C k) (b : Budget V k) :
    ∃ x, IsInFractionalBudgetCore inst b x

/-- Integral committees are fractional-feasible via their indicator weights. -/
noncomputable def indicatorCommittee (W : Finset C) : FractionalCommittee C :=
  fun c => if c ∈ W then 1 else 0

lemma indicatorCommittee_fractionalUtility
    (inst : ABCInstance V C k) (W : Finset C) (i : V) :
    fractionalUtility inst (indicatorCommittee W) i =
      (inst.utility W i : ℝ) := by
  simp [fractionalUtility, indicatorCommittee, ABCInstance.utility, Finset.inter_comm]

lemma indicatorCommittee_feasible_for
    (inst : ABCInstance V C k) (b : Budget V k)
    (S : Finset V) (T : Finset C)
    (_hT_sub : T ⊆ inst.candidates)
    (hT_budget : (T.card : ℚ) ≤ b.sum S) :
    IsFractionalFeasibleFor inst b S (indicatorCommittee T) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    by_cases hcT : c ∈ T <;> simp [indicatorCommittee, hcT]
  · simpa [indicatorCommittee] using
      (Rat.cast_le.mpr hT_budget : ((T.card : ℚ) : ℝ) ≤ (b.sum S : ℝ))

/-- Budget-core stability is preserved when a committee is enlarged. -/
theorem IsInBudgetCore.mono_of_subset
    (inst : ABCInstance V C k) (b : Budget V k) {W W' : Finset C}
    (hcore : IsInBudgetCore inst b W)
    (hWW' : W ⊆ W')
    (hW'_sub : W' ⊆ inst.candidates)
    (hW'_card : W'.card ≤ k) :
    IsInBudgetCore inst b W' := by
  rcases hcore with ⟨_hW_sub, _hW_card, hstable⟩
  refine ⟨hW'_sub, hW'_card, ?_⟩
  intro S T hS_sub hT_sub hS_nonempty hT_budget
  obtain ⟨i, hiS, hi⟩ := hstable S T hS_sub hT_sub hS_nonempty hT_budget
  refine ⟨i, hiS, ?_⟩
  have hsub : W ∩ inst.approves i ⊆ W' ∩ inst.approves i := by
    intro c hc
    simp only [Finset.mem_inter] at hc ⊢
    exact ⟨hWW' hc.1, hc.2⟩
  exact le_trans hi (Finset.card_le_card hsub)

end ABCVoting.Existence.CoreFewVoters
