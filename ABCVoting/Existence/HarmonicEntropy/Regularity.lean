import ABCVoting.Existence.HarmonicEntropy.Entropy
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Regularity of the water-filling harmonic entropy

Water levels are finite maxima of linear functions. The harmonic entropy is therefore
concave, and its uniform summable bound gives continuity on probability vectors.
-/

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators

variable {ι : Type*} [Fintype ι]

/-- Every water level depends continuously on the coordinates. -/
theorem continuous_level (l : ℕ) :
    Continuous (fun v : ι → ℝ => level v l) := by
  classical
  unfold level
  apply Continuous.finset_sup'_apply
  intro J _
  exact (continuous_finsetSum J fun i _ => continuous_apply i).div_const _

/-- Every water level is a convex function of the coordinates. -/
theorem convexOn_level (l : ℕ) :
    ConvexOn ℝ Set.univ (fun v : ι → ℝ => level v l) := by
  classical
  refine ⟨convex_univ, ?_⟩
  intro v _ w _ a b ha hb _
  apply Finset.sup'_le
  intro J _
  calc
    (∑ i ∈ J, (a • v + b • w) i) / ((l : ℝ) + J.card) =
        a * ((∑ i ∈ J, v i) / ((l : ℝ) + J.card)) +
        b * ((∑ i ∈ J, w i) / ((l : ℝ) + J.card)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
        ← mul_sum, add_div, mul_div_assoc]
    _ ≤ a * level v l + b * level w l :=
      add_le_add (mul_le_mul_of_nonneg_left (ratio_le_level v l J) ha)
        (mul_le_mul_of_nonneg_left (ratio_le_level w l J) hb)

/-- The set of probability vectors is convex. -/
theorem convex_probabilityVectors :
    Convex ℝ {v : ι → ℝ | IsProbabilityVector v} := by
  intro v hv w hw a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hv.1 i)) (mul_nonneg hb (hw.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, hv.2, hw.2, mul_one, hab]

/-- The harmonic entropy is continuous on the probability simplex. -/
theorem continuousOn_harmonicEntropy :
    ContinuousOn (harmonicEntropy : (ι → ℝ) → ℝ) {v | IsProbabilityVector v} := by
  have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  have hbound : Summable (fun n : ℕ =>
      (Fintype.card ι : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    simpa only [mul_one_div] using hshift.mul_left (Fintype.card ι : ℝ)
  apply continuousOn_tsum (u := fun n : ℕ =>
    (Fintype.card ι : ℝ) / ((n : ℝ) + 1) ^ 2)
  · intro l
    exact (continuous_const.sub (continuous_level l)).continuousOn
  · exact hbound
  · intro l v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (entropyTerm_nonneg hv l)]
    exact entropyTerm_le hv l

/-- The harmonic entropy is concave on the probability simplex. -/
theorem concaveOn_harmonicEntropy :
    ConcaveOn ℝ {v : ι → ℝ | IsProbabilityVector v} harmonicEntropy := by
  refine ⟨convex_probabilityVectors, ?_⟩
  intro v hv w hw a b ha hb hab
  have hz := convex_probabilityVectors hv hw ha hb hab
  have hterm (l : ℕ) :
      a * entropyTerm v l + b * entropyTerm w l ≤
        entropyTerm (a • v + b • w) l := by
    have hlevel := (convexOn_level (ι := ι) l).2 (Set.mem_univ v)
      (Set.mem_univ w) ha hb hab
    simp only [smul_eq_mul] at hlevel
    unfold entropyTerm
    nlinarith [congrArg (fun t : ℝ => t * (1 / ((l : ℝ) + 1))) hab]
  have hsum := Summable.tsum_le_tsum hterm
    (((summable_entropyTerm hv).mul_left a).add
      ((summable_entropyTerm hw).mul_left b))
    (summable_entropyTerm hz)
  simpa only [harmonicEntropy, Summable.tsum_add ((summable_entropyTerm hv).mul_left a)
    ((summable_entropyTerm hw).mul_left b), tsum_mul_left, smul_eq_mul] using hsum

end ABCVoting.HarmonicEntropy

