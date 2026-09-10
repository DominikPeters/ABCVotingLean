import ABCVoting.Existence.HarmonicEntropy.Symmetry
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Values and finite truncations of harmonic entropy

The uniform vector maximizes entropy, with value the harmonic number one less
than its dimension. The reciprocal-difference series gives an explicit bound
for the error of finite truncation.
-/

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators Filter
open scoped Topology

private lemma reciprocal_difference_sum (T d N : ℕ) :
    (∑ n ∈ range N, (1 / ((n + T : ℕ) + 1 : ℝ) -
      1 / ((n + T + d : ℕ) + 1 : ℝ))) =
    (∑ a ∈ range d, 1 / ((a + T : ℕ) + 1 : ℝ)) -
      ∑ a ∈ range d, 1 / ((N + a + T : ℕ) + 1 : ℝ) := by
  let g (n : ℕ) : ℝ := 1 / ((n + T : ℕ) + 1 : ℝ)
  have h1 := sum_range_add g N d
  have h2 := sum_range_add g d N
  rw [Nat.add_comm d N] at h2
  simp only [g] at h1 h2
  simp only [sum_sub_distrib]
  simp_rw [show ∀ n, n + T + d = d + n + T by omega]
  linarith

/-- The reciprocal differences telescope to a finite shifted harmonic sum. -/
lemma hasSum_reciprocal_difference (T d : ℕ) :
    HasSum (fun n : ℕ => 1 / ((n + T : ℕ) + 1 : ℝ) -
      1 / ((n + T + d : ℕ) + 1 : ℝ))
      (∑ a ∈ range d, 1 / ((a + T : ℕ) + 1 : ℝ)) := by
  have hn (n : ℕ) : 0 ≤ 1 / ((n + T : ℕ) + 1 : ℝ) -
      1 / ((n + T + d : ℕ) + 1 : ℝ) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    norm_cast
    omega
  apply (hasSum_iff_tendsto_nat_of_nonneg hn _).mpr
  simp_rw [reciprocal_difference_sum]
  have hz : Tendsto (fun N : ℕ =>
      ∑ a ∈ range d, 1 / ((N + a + T : ℕ) + 1 : ℝ)) atTop (𝓝 0) := by
    have hterm (a : ℕ) : Tendsto
        (fun N : ℕ => 1 / ((N + a + T : ℕ) + 1 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.add_assoc] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat (a + T))
    simpa using tendsto_finsetSum (range d) (fun a _ => hterm a)
  simpa using tendsto_const_nhds.sub hz

variable {ι : Type*} [Fintype ι]

/-- The uniform probability vector. -/
noncomputable def uniformVector (ι : Type*) [Fintype ι] : ι → ℝ :=
  fun _ => 1 / Fintype.card ι

lemma probability_uniformVector [Nonempty ι] :
    IsProbabilityVector (uniformVector ι) := by
  refine ⟨fun _ => by unfold uniformVector; positivity, ?_⟩
  simp [uniformVector, Fintype.card_ne_zero]

lemma level_uniformVector [Nonempty ι] (l : ℕ) :
    level (uniformVector ι) l = 1 / ((l : ℝ) + Fintype.card ι) := by
  classical
  apply le_antisymm
  · apply Finset.sup'_le
    intro J _
    have hcard : (J.card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast card_le_card (subset_univ J)
    have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    by_cases hJ : J.Nonempty
    · have hj : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
      have hden : (0 : ℝ) < l + J.card := by positivity
      simp only [uniformVector, sum_const, nsmul_eq_mul]
      rw [mul_one_div, div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (sub_nonneg.mpr hcard)]
    · simp only [not_nonempty_iff_eq_empty.mp hJ, sum_empty, zero_div]
      positivity
  · exact level_lower_bound probability_uniformVector l

/-- Entropy is zero for a unit point mass. -/
lemma harmonicEntropy_pointMass [DecidableEq ι] (a : ι) :
    harmonicEntropy (fun i => if i = a then (1 : ℝ) else 0) = 0 := by
  have hv : IsProbabilityVector (fun i => if i = a then (1 : ℝ) else 0) := by
    constructor
    · intro i; positivity
    · simp
  have hlevel (l : ℕ) :
      level (fun i => if i = a then (1 : ℝ) else 0) l = 1 / ((l : ℝ) + 1) := by
    apply le_antisymm (level_upper_bound hv l)
    simpa using ratio_le_level (fun i => if i = a then (1 : ℝ) else 0) l {a}
  simp [harmonicEntropy, entropyTerm, hlevel]

/-- A uniform vector in dimension d has entropy H_(d-1). -/
theorem harmonicEntropy_uniformVector [Nonempty ι] :
    harmonicEntropy (uniformVector ι) = (harmonic (Fintype.card ι - 1) : ℝ) := by
  have hd : Fintype.card ι - 1 + 1 = Fintype.card ι := by
    have := Fintype.card_pos (α := ι)
    omega
  have h := (hasSum_reciprocal_difference 0 (Fintype.card ι - 1)).tsum_eq
  have he (n : ℕ) : ((n + (Fintype.card ι - 1) : ℕ) : ℝ) + 1 =
      (n : ℝ) + Fintype.card ι := by
    norm_cast
    omega
  simp only [Nat.add_zero] at h
  simp_rw [he] at h
  simpa [harmonicEntropy, entropyTerm, level_uniformVector, harmonic,
    Nat.cast_add, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using h

/-- The uniform vector maximizes harmonic entropy on the probability simplex. -/
theorem harmonicEntropy_le_uniformVector {v : ι → ℝ} (hv : IsProbabilityVector v) :
    harmonicEntropy v ≤ harmonicEntropy (uniformVector ι) := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp hv.card_pos
  apply Summable.tsum_le_tsum _ (summable_entropyTerm hv)
    (summable_entropyTerm probability_uniformVector)
  intro l
  simp only [entropyTerm, level_uniformVector]
  exact sub_le_sub_left (level_lower_bound hv l) _

/-- The first T summands of harmonic entropy. -/
noncomputable def truncatedEntropy (v : ι → ℝ) (T : ℕ) : ℝ :=
  ∑ l ∈ range T, entropyTerm v l

/-- The truncation error is the sum of the remaining entropy terms. -/
lemma harmonicEntropy_sub_truncatedEntropy {v : ι → ℝ} (hv : IsProbabilityVector v) (T : ℕ) :
    harmonicEntropy v - truncatedEntropy v T = ∑' n, entropyTerm v (n + T) := by
  have h := (summable_entropyTerm hv).sum_add_tsum_nat_add T
  exact sub_eq_iff_eq_add.mpr (by simpa [harmonicEntropy, truncatedEntropy, add_comm] using h.symm)

/-- Finite truncation underestimates entropy, with an explicit uniform error. -/
theorem truncatedEntropy_error {v : ι → ℝ} (hv : IsProbabilityVector v) (T : ℕ) :
    0 ≤ harmonicEntropy v - truncatedEntropy v T ∧
      harmonicEntropy v - truncatedEntropy v T ≤
        ((Fintype.card ι : ℝ) - 1) / ((T : ℝ) + 1) := by
  rw [harmonicEntropy_sub_truncatedEntropy hv T]
  have hd : Fintype.card ι - 1 + 1 = Fintype.card ι := by
    have := hv.card_pos
    omega
  constructor
  · exact tsum_nonneg (fun n => entropyTerm_nonneg hv _)
  · calc
      (∑' n, entropyTerm v (n + T)) ≤
          ∑' n : ℕ, (1 / ((n + T : ℕ) + 1 : ℝ) -
            1 / ((n + T + (Fintype.card ι - 1) : ℕ) + 1 : ℝ)) := by
        apply Summable.tsum_le_tsum _ ((summable_nat_add_iff T).mpr (summable_entropyTerm hv))
          (hasSum_reciprocal_difference T (Fintype.card ι - 1)).summable
        intro n
        unfold entropyTerm
        have hh := level_lower_bound hv (n + T)
        have he : ((n + T + (Fintype.card ι - 1) : ℕ) + 1 : ℝ) =
            ((n + T : ℕ) : ℝ) + Fintype.card ι := by
          norm_cast
          omega
        rw [he]
        exact sub_le_sub_left hh _
      _ = ∑ a ∈ range (Fintype.card ι - 1), 1 / ((a + T : ℕ) + 1 : ℝ) :=
        (hasSum_reciprocal_difference T (Fintype.card ι - 1)).tsum_eq
      _ ≤ ∑ _a ∈ range (Fintype.card ι - 1), 1 / ((T : ℝ) + 1) := by
        apply sum_le_sum
        intro a _
        apply one_div_le_one_div_of_le (by positivity)
        norm_cast
        omega
      _ = ((Fintype.card ι : ℝ) - 1) / ((T : ℝ) + 1) := by
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one_div]
        congr 1
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ Fintype.card ι)

end ABCVoting.HarmonicEntropy

