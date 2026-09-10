import ABCVoting.Rules.HarmonicEntropy.Defs
import ABCVoting.Existence.HarmonicEntropy.LocalOptimality

/-!
# Core guarantees for the harmonic entropy rule

Every winning committee satisfies the existing Hare-core axiom. More generally,
the guarantee holds for each admissible internal payment capacity q.
-/

open ABCVoting.HarmonicEntropy
namespace ABCInstance
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

theorem harmonicEntropyRule_is_in_core [Nonempty V] (inst : ABCInstance V C k)
    (W : Finset C) {q : ℝ}
    (hlo : (Fintype.card V : ℝ) / (k + 1) < q)
    (hhi : q ≤ (Fintype.card V : ℝ) / k)
    (hW : W ∈ harmonicEntropyRule q inst) : inst.is_in_core W := by
  obtain ⟨hsize, hmax⟩ := (mem_harmonicEntropyRule_iff inst W q).mp hW
  exact is_in_core_of_maximum inst W hsize hlo hhi hmax

/-- Every outcome of the default harmonic entropy rule lies in the ordinary core. -/
theorem HarmonicEntropy_is_in_core [Nonempty V] (inst : ABCInstance V C k)
    (W : Finset C) (hW : W ∈ HarmonicEntropy inst) : inst.is_in_core W := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hk : (0 : ℝ) < k := by exact_mod_cast inst.k_pos
  exact harmonicEntropyRule_is_in_core inst W
    (div_lt_div_of_pos_left hn hk (by linarith)) le_rfl hW

end ABCInstance
