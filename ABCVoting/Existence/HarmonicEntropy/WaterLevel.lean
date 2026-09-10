import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic

/-!
# Finite water-filling levels

This file concerns finite real vectors only. `excess v t` is the mass above
height `t`. `level v l` is the maximum subset ratio from the water-filling
harmonic entropy, with the empty subset contributing zero. For nonnegative vectors
on a nonempty type, this agrees with taking only nonempty subsets.
-/

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators

variable {ι : Type*} [Fintype ι]

/-- Mass above a given height. -/
def excess (v : ι → ℝ) (t : ℝ) : ℝ := ∑ i, max (v i - t) 0

/-- The maximum subset ratio, including the empty subset with value zero. -/
noncomputable def level (v : ι → ℝ) (l : ℕ) : ℝ :=
  (univ : Finset (Finset ι)).sup' univ_nonempty
    (fun J => (∑ i ∈ J, v i) / ((l : ℝ) + J.card))

lemma excess_nonneg (v : ι → ℝ) (t : ℝ) : 0 ≤ excess v t := by
  classical
  exact Finset.sum_nonneg fun i _ => le_max_right _ _

lemma excess_antitone (v : ι → ℝ) : Antitone (excess v) := by
  classical
  intro s t hst
  exact sum_le_sum fun i _ => max_le_max (sub_le_sub_left hst _) le_rfl

lemma excess_eq_sum_filter (v : ι → ℝ) (t : ℝ) :
    excess v t = ∑ i ∈ univ.filter (fun i => t < v i), (v i - t) := by
  classical
  simp only [excess, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : t < v i
  · simp [h, max_eq_left (sub_nonneg.mpr h.le)]
  · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

lemma sum_sub_le_excess (v : ι → ℝ) (t : ℝ) (J : Finset ι) :
    ∑ i ∈ J, (v i - t) ≤ excess v t := by
  classical
  exact (sum_le_sum (fun i (_ : i ∈ J) => le_max_left (v i - t) 0)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun i _ _ => le_max_right (v i - t) 0))

lemma level_nonneg (v : ι → ℝ) (l : ℕ) : 0 ≤ level v l := by
  classical
  have h := (univ : Finset (Finset ι)).le_sup'
    (fun J => (∑ i ∈ J, v i) / ((l : ℝ) + J.card)) (mem_univ (∅ : Finset ι))
  simpa [level] using h

lemma ratio_le_level (v : ι → ℝ) (l : ℕ) (J : Finset ι) :
    (∑ i ∈ J, v i) / ((l : ℝ) + J.card) ≤ level v l := by
  classical
  exact Finset.le_sup'
    (fun J : Finset ι => (∑ i ∈ J, v i) / ((l : ℝ) + J.card)) (mem_univ J)

/-- Subset inequalities are equivalent to a single excess-mass inequality. -/
lemma level_le_iff (v : ι → ℝ) (l : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    level v l ≤ t ↔ excess v t ≤ (l : ℝ) * t := by
  classical
  constructor
  · intro h
    let J := univ.filter (fun i => t < v i)
    by_cases hJ : J.Nonempty
    · have hd : 0 < (l : ℝ) + J.card := by
        have : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
        positivity
      have hratio := (div_le_iff₀ hd).mp ((ratio_le_level v l J).trans h)
      rw [excess_eq_sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul]
      change (∑ i ∈ J, v i) - (J.card : ℝ) * t ≤ (l : ℝ) * t
      nlinarith
    · have hJ0 : J = ∅ := not_nonempty_iff_eq_empty.mp hJ
      rw [excess_eq_sum_filter]
      change (∑ i ∈ J, (v i - t)) ≤ _
      simp only [hJ0, sum_empty]
      positivity
  · intro h
    apply Finset.sup'_le
    intro J _
    by_cases hJ : J.Nonempty
    · have hd : 0 < (l : ℝ) + J.card := by
        have : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
        positivity
      apply (div_le_iff₀ hd).mpr
      have hj := (sum_sub_le_excess v t J).trans h
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hj
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp hJ, ht]

/-- At the maximum subset ratio, the released mass exactly fills `l` coordinates. -/
lemma excess_level (v : ι → ℝ) (l : ℕ) :
    excess v (level v l) = (l : ℝ) * level v l := by
  classical
  have hu := (level_le_iff v l (level_nonneg v l)).mp le_rfl
  obtain ⟨J, _, hJ⟩ := Finset.exists_mem_eq_sup' (s := (univ : Finset (Finset ι)))
    univ_nonempty (fun J => (∑ i ∈ J, v i) / ((l : ℝ) + J.card))
  change level v l = _ at hJ
  apply le_antisymm hu
  by_cases hne : J.Nonempty
  · have hd : (0 : ℝ) < (l : ℝ) + J.card := by
      have : (0 : ℝ) < J.card := by exact_mod_cast hne.card_pos
      positivity
    have hp := (eq_div_iff hd.ne').mp hJ
    have hh := sum_sub_le_excess v (level v l) J
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hh
    nlinarith
  · have hz : level v l = 0 := by simpa [not_nonempty_iff_eq_empty.mp hne] using hJ
    simpa [hz] using excess_nonneg v 0

/-- For a positive number of new coordinates, the excess equation has one
nonnegative solution. No positive-total-mass assumption is needed. -/
lemma level_eq_of_excess_eq (v : ι → ℝ) {l : ℕ} (hl : 0 < l)
    {t : ℝ} (ht : 0 ≤ t) (h : excess v t = (l : ℝ) * t) : level v l = t := by
  classical
  apply le_antisymm ((level_le_iff v l ht).mpr h.le)
  by_contra hn
  have hlt : level v l < t := lt_of_not_ge hn
  have he := excess_antitone v hlt.le
  rw [h, excess_level] at he
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  nlinarith

lemma level_antitone (v : ι → ℝ) : Antitone (level v) := by
  classical
  intro m n hmn
  apply (level_le_iff v n (level_nonneg v m)).mpr
  rw [excess_level]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (level_nonneg v m)

/-- The water-filling operation adds one coordinate and caps all old ones. -/
noncomputable def fill (v : ι → ℝ) : Option ι → ℝ
  | none => level v 1
  | some i => min (v i) (level v 1)

lemma fill_nonneg (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) : ∀ i, 0 ≤ fill v i := by
  classical
  intro i
  cases i with
  | none => exact level_nonneg v 1
  | some i => exact le_min (hv i) (level_nonneg v 1)

lemma fill_some_le (v : ι → ℝ) (i : ι) : fill v (some i) ≤ v i := by
  classical
  exact min_le_left _ _

/-- Filling preserves total mass. -/
lemma sum_fill (v : ι → ℝ) : ∑ i, fill v i = ∑ i, v i := by
  classical
  have hcoord (i : ι) :
      min (v i) (level v 1) + max (v i - level v 1) 0 = v i := by
    rcases le_total (v i) (level v 1) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
  have hsum := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => hcoord i)
  rw [sum_add_distrib] at hsum
  have he := excess_level v 1
  simp only [Nat.cast_one, one_mul, excess] at he
  simp only [Fintype.sum_option, fill]
  linarith

lemma excess_fill (v : ι → ℝ) {t : ℝ} (ht : t ≤ level v 1) :
    excess (fill v) t = excess v t - t := by
  classical
  have hcoord (i : ι) :
      max (min (v i) (level v 1) - t) 0 =
        max (v i - t) 0 - max (v i - level v 1) 0 := by
    rcases le_total (v i) (level v 1) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr ht),
        max_eq_left (sub_nonneg.mpr (ht.trans h)),
        max_eq_left (sub_nonneg.mpr h)]
      ring
  simp only [excess, Fintype.sum_option, fill]
  simp_rw [hcoord]
  rw [sum_sub_distrib]
  have he := excess_level v 1
  simp only [Nat.cast_one, one_mul, excess] at he
  rw [he, max_eq_left (sub_nonneg.mpr ht)]
  ring

/-- The zeroth level is the largest coordinate, with zero as a lower bound. -/
lemma level_zero_le_iff (v : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    level v 0 ≤ t ↔ ∀ i, v i ≤ t := by
  classical
  rw [level_le_iff v 0 ht]
  simp only [Nat.cast_zero, zero_mul]
  constructor
  · intro h i
    have hi : max (v i - t) 0 ≤ excess v t :=
      single_le_sum (fun j _ => le_max_right (v j - t) 0) (mem_univ i)
    have := (le_max_left (v i - t) 0).trans (hi.trans h)
    linarith
  · intro h
    have hz : excess v t = 0 := by
      apply sum_eq_zero
      intro i _
      exact max_eq_right (sub_nonpos.mpr (h i))
    exact hz.le

lemma level_fill_zero (v : ι → ℝ) : level (fill v) 0 = level v 1 := by
  classical
  apply le_antisymm
  · apply (level_zero_le_iff _ (level_nonneg v 1)).mpr
    intro i
    cases i with
    | none => exact le_rfl
    | some i => exact min_le_right _ _
  · exact (level_zero_le_iff (fill v) (level_nonneg (fill v) 0)).mp le_rfl none

/-- Water-filling shifts every level by one. -/
theorem level_fill (v : ι → ℝ) (l : ℕ) : level (fill v) l = level v (l + 1) := by
  classical
  cases l with
  | zero => simpa using level_fill_zero v
  | succ l =>
    apply level_eq_of_excess_eq _ (Nat.succ_pos _) (level_nonneg v _)
    rw [excess_fill v (level_antitone v (by omega)), excess_level]
    push_cast
    ring

end ABCVoting.HarmonicEntropy
