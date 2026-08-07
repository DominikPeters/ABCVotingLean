import ABCVoting.Axioms.Core
import ABCVoting.Existence.CoreFewVoters.Normality

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-!
Few-voters theorem statements. The normality proof is the intended future work
that discharges `integralizable_of_card_voters_le_five`.
-/

/-- Equal rational budget corresponding to the current unweighted ABC core. -/
noncomputable def equalBudget
    (V : Type*) [Fintype V] [Nonempty V] (k : ℕ) : Budget V k where
  amount := fun _ => (k : ℚ) / (Fintype.card V : ℚ)
  nonneg := by
    intro i
    exact div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg (Fintype.card V))
  sum_amount := by
    rw [sum_const, nsmul_eq_mul]
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
    have hcard_ne : (Fintype.card V : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hcard_pos)
    field_simp [hcard_ne]
    rw [Fintype.card]
    ring

/-- Normality/integralizability target for at most five voters. -/
theorem integralizable_of_card_voters_le_five
    (inst : ABCInstance V C k)
    (hV : Fintype.card V ≤ 5) :
    Integralizable inst := by
  exact integralizable_of_type_integralizable inst
    (typeIntegralizable_of_card_voters_le_five inst hV)

/-- Budgeted core existence for at most five voters. -/
theorem exists_budget_core_of_card_voters_le_five
    (inst : ABCInstance V C k) (b : Budget V k)
    (hV : Fintype.card V ≤ 5) :
    ∃ W : Finset C,
      W ⊆ inst.candidates ∧ W.card = k ∧ IsInBudgetCore inst b W :=
  exists_budget_core_of_integralizable inst b
    (integralizable_of_card_voters_le_five inst hV)

/-- Equal-budget budgeted core implies the existing unweighted core definition. -/
theorem is_in_core_of_equal_budget_core
    [Nonempty V] (inst : ABCInstance V C k) (W : Finset C)
    (hcore : IsInBudgetCore inst (equalBudget V k) W) :
    inst.is_in_core W := by
  rcases hcore with ⟨_hW_sub, _hW_card, hstable⟩
  intro S T l hl hlarge
  have hS_sub : S ⊆ inst.voters := Finset.subset_univ _
  have hT_sub : T ⊆ inst.candidates := Finset.subset_univ _
  rcases hlarge with ⟨hlarge, hT_card⟩
  refine hstable S T hS_sub hT_sub ?_ ?_
  · exact inst.l_large_nonempty S l hl Fintype.card_pos hlarge
  · dsimp [Budget.sum, equalBudget]
    rw [sum_const, nsmul_eq_mul]
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
    have hcard_ne : (Fintype.card V : ℚ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hcard_pos)
    field_simp [hcard_ne]
    have hlarge' : l * Fintype.card V ≤ S.card * k := by
      simpa [ABCInstance.is_l_large] using hlarge
    have hnat : T.card * Fintype.card V ≤ S.card * k :=
      le_trans (Nat.mul_le_mul_right _ hT_card) hlarge'
    exact_mod_cast hnat

/-- Core existence for profiles with at most five voters, in the existing API. -/
theorem exists_core_of_card_voters_le_five
    [Nonempty V] (inst : ABCInstance V C k)
    (hV : Fintype.card V ≤ 5) :
    ∃ W : Finset C, W ⊆ inst.candidates ∧ W.card = k ∧ inst.is_in_core W := by
  obtain ⟨W, hW_sub, hW_card, hW_core⟩ :=
    exists_budget_core_of_card_voters_le_five inst (equalBudget V k) hV
  exact ⟨W, hW_sub, hW_card, is_in_core_of_equal_budget_core inst W hW_core⟩

end ABCVoting.Existence.CoreFewVoters
