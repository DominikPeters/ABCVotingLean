import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic

/-!
# Finite committee maximization

A real-valued objective attains a maximum among committees of a prescribed
feasible size. This fact does not depend on the payment or entropy construction.
-/

namespace ABCVoting.FiniteExchange

variable {C : Type*}

/-- A real-valued function on committees attains a maximum among committees of
a prescribed feasible size. -/
theorem exists_maximizing_committee [Fintype C] (k : ℕ) (hk : k ≤ Fintype.card C)
    (value : Finset C → ℝ) :
    ∃ W : Finset C, W.card = k ∧ ∀ T : Finset C, T.card = k → value T ≤ value W := by
  classical
  obtain ⟨W, _, hW⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset C).card by simpa using hk)
  let committees := (Finset.univ : Finset (Finset C)).filter (fun T => T.card = k)
  have hnonempty : committees.Nonempty := ⟨W, by simp [committees, hW]⟩
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image committees value hnonempty
  refine ⟨W, (Finset.mem_filter.mp hW).2, ?_⟩
  intro T hT
  exact hmax T (by simp [committees, hT])

end ABCVoting.FiniteExchange
