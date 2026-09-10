import ABCVoting.Existence.HarmonicEntropy.Symmetry

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators

section FillAt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def replaceEmbedding (z : ι) : ι ↪ Option ι where
  toFun a := if a = z then none else some a
  inj' := by
    intro a b hab
    by_cases ha : a = z <;> by_cases hb : b = z <;> simp_all

/-- Water filling using an existing zero coordinate for the newly added mass. -/
noncomputable def fillAt (v : ι → ℝ) (z : ι) : ι → ℝ :=
  fill v ∘ replaceEmbedding z

@[simp] lemma fillAt_same (v : ι → ℝ) (z : ι) :
    fillAt v z z = level v 1 := by
  simp [fillAt, replaceEmbedding, fill]

lemma fillAt_other (v : ι → ℝ) (z a : ι) (ha : a ≠ z) :
    fillAt v z a = min (v a) (level v 1) := by
  simp [fillAt, replaceEmbedding, fill, ha]

private lemma fill_zero_outside_embedding (v : ι → ℝ) (z : ι) (hz : v z = 0)
    (j : Option ι) (hj : j ∉ Set.range (replaceEmbedding z)) : fill v j = 0 := by
  cases j with
  | none =>
    exact False.elim (hj ⟨z, by simp [replaceEmbedding]⟩)
  | some a =>
    have ha : a = z := by
      by_contra ha
      exact hj ⟨a, by simp [replaceEmbedding, ha]⟩
    subst a
    simp [fill, hz, level_nonneg]

lemma sum_fillAt (v : ι → ℝ) (z : ι) (hz : v z = 0) :
    ∑ a, fillAt v z a = ∑ a, v a := by
  rw [← sum_fill v]
  apply Finset.sum_of_injOn (replaceEmbedding z) (replaceEmbedding z).injective.injOn
    (fun _ _ => mem_univ _)
  · intro j _ hj
    apply fill_zero_outside_embedding v z hz j
    simpa using hj
  · intro a _
    rfl

lemma probability_fillAt {v : ι → ℝ} (hv : IsProbabilityVector v) (z : ι)
    (hz : v z = 0) : IsProbabilityVector (fillAt v z) := by
  exact ⟨fun a => fill_nonneg v hv.1 _, (sum_fillAt v z hz).trans hv.2⟩

lemma harmonicEntropy_fillAt {v : ι → ℝ} (hv : IsProbabilityVector v) (z : ι)
    (hz : v z = 0) (a : ι) (ha : ∀ b, v b ≤ v a) :
    harmonicEntropy (fillAt v z) - harmonicEntropy v = v a := by
  rw [fillAt, harmonicEntropy_comp_embedding (replaceEmbedding z) (fill v)
    (fill_zero_outside_embedding v z hz)]
  exact harmonicEntropy_fill_sub_of_max hv a ha

end FillAt

end ABCVoting.HarmonicEntropy

