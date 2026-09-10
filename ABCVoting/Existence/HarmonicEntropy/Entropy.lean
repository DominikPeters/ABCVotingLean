import ABCVoting.Existence.HarmonicEntropy.WaterLevel
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The water-filling harmonic entropy and its exact gain

The harmonic entropy is defined on finite probability vectors. Its summability follows
from a bound by a constant multiple of a convergent square-reciprocal series.
The level shift then gives its exact increase under `fill`.
-/

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- A finite vector with nonnegative coordinates and unit total mass. -/
def IsProbabilityVector (v : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1

lemma IsProbabilityVector.card_pos {v : ι → ℝ} (hv : IsProbabilityVector v) :
    0 < Fintype.card ι := by
  classical
  by_contra hn
  have hz : Fintype.card ι = 0 := Nat.eq_zero_of_not_pos hn
  haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hz
  have h := hv.2
  simp at h

lemma IsProbabilityVector.fill {v : ι → ℝ} (hv : IsProbabilityVector v) :
    IsProbabilityVector (fill v) := by
  exact ⟨fill_nonneg v hv.1, (sum_fill v).trans hv.2⟩

lemma level_lower_bound {v : ι → ℝ} (hv : IsProbabilityVector v) (l : ℕ) :
    1 / ((l : ℝ) + Fintype.card ι) ≤ level v l := by
  simpa [hv.2] using ratio_le_level v l univ

lemma level_upper_bound {v : ι → ℝ} (hv : IsProbabilityVector v) (l : ℕ) :
    level v l ≤ 1 / ((l : ℝ) + 1) := by
  classical
  apply Finset.sup'_le
  intro J _
  by_cases hJ : J.Nonempty
  · have hsum : (∑ i ∈ J, v i) ≤ 1 := by
      rw [← hv.2]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _ => hv.1 i)
    have hc : (1 : ℝ) ≤ J.card := by exact_mod_cast hJ.card_pos
    exact div_le_div₀ (by norm_num) hsum (by positivity) (by linarith)
  · simp only [not_nonempty_iff_eq_empty.mp hJ, sum_empty, zero_div]
    positivity

/-- The summand in the harmonic entropy. -/
noncomputable def entropyTerm (v : ι → ℝ) (l : ℕ) : ℝ :=
  1 / ((l : ℝ) + 1) - level v l

lemma entropyTerm_nonneg {v : ι → ℝ} (hv : IsProbabilityVector v) (l : ℕ) :
    0 ≤ entropyTerm v l := by
  exact sub_nonneg.mpr (level_upper_bound hv l)

lemma entropyTerm_le {v : ι → ℝ} (hv : IsProbabilityVector v) (l : ℕ) :
    entropyTerm v l ≤ (Fintype.card ι : ℝ) / ((l : ℝ) + 1) ^ 2 := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hv.card_pos
  have hl1 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hld : (0 : ℝ) < (l : ℝ) + Fintype.card ι := by positivity
  calc
    entropyTerm v l ≤ 1 / ((l : ℝ) + 1) - 1 / ((l : ℝ) + Fintype.card ι) :=
      sub_le_sub_left (level_lower_bound hv l) _
    _ = ((Fintype.card ι : ℝ) - 1) /
        (((l : ℝ) + 1) * ((l : ℝ) + Fintype.card ι)) := by
      field_simp
      ring
    _ ≤ (Fintype.card ι : ℝ) / ((l : ℝ) + 1) ^ 2 :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)

lemma summable_entropyTerm {v : ι → ℝ} (hv : IsProbabilityVector v) :
    Summable (entropyTerm v) := by
  have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  apply Summable.of_nonneg_of_le (entropyTerm_nonneg hv) (entropyTerm_le hv)
  simpa only [mul_one_div] using hshift.mul_left (Fintype.card ι : ℝ)

/-- The harmonic entropy used in the water-filling argument. -/
noncomputable def harmonicEntropy (v : ι → ℝ) : ℝ := ∑' l, entropyTerm v l

lemma tendsto_level_zero {v : ι → ℝ} (hv : IsProbabilityVector v) :
    Tendsto (level v) atTop (𝓝 0) := by
  exact squeeze_zero (level_nonneg v) (level_upper_bound hv)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- The gain in a finite partial sum telescopes exactly. -/
lemma sum_entropyTerm_fill_sub (v : ι → ℝ) (T : ℕ) :
    ∑ l ∈ range T, (entropyTerm (fill v) l - entropyTerm v l) =
      level v 0 - level v T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ih]
    simp only [entropyTerm, level_fill]
    ring

/-- Water-filling increases the harmonic entropy by the old maximum coordinate
(expressed as the zeroth water level). -/
theorem harmonicEntropy_fill_sub {v : ι → ℝ} (hv : IsProbabilityVector v) :
    harmonicEntropy (fill v) - harmonicEntropy v = level v 0 := by
  have hlim := ((summable_entropyTerm hv.fill).hasSum.sub
    (summable_entropyTerm hv).hasSum).tendsto_sum_nat
  simp_rw [sum_entropyTerm_fill_sub] at hlim
  have hother : Tendsto (fun T => level v 0 - level v T) atTop (𝓝 (level v 0)) := by
    simpa using tendsto_const_nhds.sub (tendsto_level_zero hv)
  exact tendsto_nhds_unique hlim hother

/-- If coordinate `i` is largest, its value is the exact harmonic entropy gain. -/
theorem harmonicEntropy_fill_sub_of_max {v : ι → ℝ} (hv : IsProbabilityVector v)
    (i : ι) (hi : ∀ j, v j ≤ v i) :
    harmonicEntropy (fill v) - harmonicEntropy v = v i := by
  classical
  rw [harmonicEntropy_fill_sub hv]
  apply le_antisymm ((level_zero_le_iff v (hv.1 i)).mpr hi)
  have h := ratio_le_level v 0 {i}
  simpa using h

end ABCVoting.HarmonicEntropy
