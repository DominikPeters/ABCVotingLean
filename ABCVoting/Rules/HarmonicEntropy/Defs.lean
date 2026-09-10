import ABCVoting.Existence.HarmonicEntropy.Payments
import ABCVoting.Existence.HarmonicEntropy.FiniteExchange
import ABCVoting.ABCRule

/-!
# The harmonic entropy voting rule

The rule returns every size-k committee maximizing the optimized entropy of
its payment system. Its public default uses the Hare quota. The real parameter
in the underlying objective is retained independently of fairness axioms.
-/

open Finset
open ABCVoting.HarmonicEntropy

namespace ABCInstance
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-- All committees maximizing harmonic entropy at the internal payment capacity q. -/
noncomputable def harmonicEntropyRule (q : ℝ) : ABCRule V C k where
  apply inst := inst.candidates.powersetCard k |>.filter (fun W =>
    ∀ T ∈ inst.candidates.powersetCard k, committeeValue inst T q ≤ committeeValue inst W q)

lemma mem_harmonicEntropyRule_iff (inst : ABCInstance V C k) (W : Finset C) (q : ℝ) :
    W ∈ harmonicEntropyRule q inst ↔
      W.card = k ∧ ∀ T : Finset C, T.card = k →
        committeeValue inst T q ≤ committeeValue inst W q := by
  simp [harmonicEntropyRule, mem_powersetCard]

/-- The rule is irresolute and always returns at least one correctly sized committee. -/
theorem harmonicEntropyRule_isWellFormed (q : ℝ) :
    (harmonicEntropyRule q : ABCRule V C k).IsWellFormed := by
  intro inst
  obtain ⟨W, hW, hmax⟩ := ABCVoting.FiniteExchange.exists_maximizing_committee
    k inst.k_le_m (fun T => committeeValue inst T q)
  refine ⟨⟨W, (mem_harmonicEntropyRule_iff inst W q).mpr ⟨hW, hmax⟩⟩, ?_⟩
  intro T hT
  exact ⟨((mem_harmonicEntropyRule_iff inst T q).mp hT).1, subset_univ T⟩

/-- The harmonic entropy rule with the standard Hare payment capacity n/k. -/
noncomputable def HarmonicEntropy : ABCRule V C k :=
  harmonicEntropyRule ((Fintype.card V : ℝ) / k)

lemma mem_HarmonicEntropy_iff (inst : ABCInstance V C k) (W : Finset C) :
    W ∈ HarmonicEntropy inst ↔ W.card = k ∧
      ∀ T : Finset C, T.card = k →
        committeeValue inst T ((Fintype.card V : ℝ) / k) ≤
          committeeValue inst W ((Fintype.card V : ℝ) / k) :=
  mem_harmonicEntropyRule_iff inst W _

theorem HarmonicEntropy_isWellFormed :
    (HarmonicEntropy : ABCRule V C k).IsWellFormed :=
  harmonicEntropyRule_isWellFormed _

end ABCInstance
