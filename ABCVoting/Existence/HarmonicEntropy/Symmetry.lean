import ABCVoting.Existence.HarmonicEntropy.Entropy

/-!
# Symmetry and zero padding of the water-filling harmonic entropy

Relabeling coordinates and adding coordinates of value zero preserve every
water level, hence preserve the harmonic entropy. These statements hold for arbitrary
finite real vectors; no unit-mass assumption is needed.
-/

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Equal excess above every nonnegative height implies equal water levels. -/
lemma level_eq_of_excess_eq_on_nonneg (v : ι → ℝ) (w : κ → ℝ)
    (h : ∀ t, 0 ≤ t → excess v t = excess w t) (l : ℕ) :
    level v l = level w l := by
  apply le_antisymm
  · apply (level_le_iff v l (level_nonneg w l)).mpr
    rw [h _ (level_nonneg w l), excess_level]
  · apply (level_le_iff w l (level_nonneg v l)).mpr
    rw [← h _ (level_nonneg v l), excess_level]

/-- Relabeling coordinates preserves excess mass. -/
lemma excess_equiv (e : ι ≃ κ) (v : κ → ℝ) (t : ℝ) :
    excess (v ∘ e) t = excess v t := by
  exact e.sum_comp (fun i => max (v i - t) 0)

/-- Relabeling coordinates preserves every water level. -/
lemma level_equiv (e : ι ≃ κ) (v : κ → ℝ) (l : ℕ) :
    level (v ∘ e) l = level v l := by
  exact level_eq_of_excess_eq_on_nonneg _ _ (fun t _ => excess_equiv e v t) l

/-- Relabeling coordinates preserves the harmonic entropy. -/
lemma harmonicEntropy_equiv (e : ι ≃ κ) (v : κ → ℝ) :
    harmonicEntropy (v ∘ e) = harmonicEntropy v := by
  unfold harmonicEntropy entropyTerm
  simp_rw [level_equiv]

/-- In particular, exchanging any two coordinates preserves the harmonic entropy. -/
lemma harmonicEntropy_swap [DecidableEq ι] (v : ι → ℝ) (i j : ι) :
    harmonicEntropy (v ∘ Equiv.swap i j) = harmonicEntropy v :=
  harmonicEntropy_equiv (Equiv.swap i j) v

/-- Add one coordinate of value zero. -/
def zeroExtend (v : ι → ℝ) : Option ι → ℝ
  | none => 0
  | some i => v i

omit [Fintype ι] in
@[simp] lemma zeroExtend_none (v : ι → ℝ) : zeroExtend v none = 0 := rfl

omit [Fintype ι] in
@[simp] lemma zeroExtend_some (v : ι → ℝ) (i : ι) :
    zeroExtend v (some i) = v i := rfl

/-- A zero coordinate contributes no excess at a nonnegative height. -/
lemma excess_zeroExtend (v : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    excess (zeroExtend v) t = excess v t := by
  simp [excess, Fintype.sum_option, zeroExtend, max_eq_right (neg_nonpos.mpr ht)]

@[simp] lemma level_zeroExtend (v : ι → ℝ) (l : ℕ) :
    level (zeroExtend v) l = level v l := by
  exact level_eq_of_excess_eq_on_nonneg _ _ (fun _ ht => excess_zeroExtend v ht) l

@[simp] lemma harmonicEntropy_zeroExtend (v : ι → ℝ) :
    harmonicEntropy (zeroExtend v) = harmonicEntropy v := by
  unfold harmonicEntropy entropyTerm
  simp_rw [level_zeroExtend]

@[simp] lemma sum_zeroExtend (v : ι → ℝ) :
    ∑ i, zeroExtend v i = ∑ i, v i := by
  simp [Fintype.sum_option, zeroExtend]

lemma IsProbabilityVector.zeroExtend {v : ι → ℝ} (hv : IsProbabilityVector v) :
    IsProbabilityVector (zeroExtend v) := by
  refine ⟨?_, (sum_zeroExtend v).trans hv.2⟩
  intro i
  cases i with
  | none => exact le_rfl
  | some i => exact hv.1 i

/-- Restricting to an injective coordinate family loses no excess when all
coordinates outside that family vanish. -/
lemma excess_comp_embedding (e : ι ↪ κ) (w : κ → ℝ)
    (hw : ∀ j, j ∉ Set.range e → w j = 0) {t : ℝ} (ht : 0 ≤ t) :
    excess (w ∘ e) t = excess w t := by
  classical
  apply Finset.sum_of_injOn e e.injective.injOn (fun _ _ => mem_univ _)
  · intro j _ hj
    have hj' : j ∉ Set.range e := by simpa using hj
    simp [hw j hj', max_eq_right (neg_nonpos.mpr ht)]
  · intro i _
    rfl

lemma level_comp_embedding (e : ι ↪ κ) (w : κ → ℝ)
    (hw : ∀ j, j ∉ Set.range e → w j = 0) (l : ℕ) :
    level (w ∘ e) l = level w l := by
  exact level_eq_of_excess_eq_on_nonneg _ _
    (fun _ ht => excess_comp_embedding e w hw ht) l

lemma harmonicEntropy_comp_embedding (e : ι ↪ κ) (w : κ → ℝ)
    (hw : ∀ j, j ∉ Set.range e → w j = 0) :
    harmonicEntropy (w ∘ e) = harmonicEntropy w := by
  unfold harmonicEntropy entropyTerm
  simp_rw [level_comp_embedding e w hw]

end ABCVoting.HarmonicEntropy

