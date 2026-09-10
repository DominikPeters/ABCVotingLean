import ABCVoting.Rules.HarmonicEntropy.Core

/-!
# Core existence through harmonic entropy

The harmonic entropy rule always returns a committee, and every returned
committee lies in the ordinary core. The existence theorem combines these
two facts.
-/

namespace ABCInstance

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-- Every approval-based committee election with a nonempty finite electorate
admits a committee of the prescribed size in the ordinary core. -/
theorem exists_core [Nonempty V] (inst : ABCInstance V C k) :
    ∃ W : Finset C, W.card = k ∧ inst.is_in_core W := by
  obtain ⟨W, hW⟩ := (HarmonicEntropy_isWellFormed inst).1
  exact ⟨W, ((mem_HarmonicEntropy_iff inst W).mp hW).1,
    HarmonicEntropy_is_in_core inst W hW⟩

end ABCInstance
