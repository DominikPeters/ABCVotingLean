import ABCVoting.Existence.HarmonicEntropy.Symmetry
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The sorted-prefix definition of the water levels

The paper defines the level as the maximum of the largest-t coordinate mass
divided by l + t, for positive prefix lengths t. This file proves that this
definition agrees with the maximum over subsets used by WaterLevel.
-/

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators

/-- The mass in the first t coordinates of a finite vector, using zero-based indices. -/
def prefixMass {d : ℕ} (v : Fin d → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ (univ : Finset (Fin d)).filter (fun i => i.val < t), v i

/-- For a decreasing vector, no subset has more mass than the prefix with
the same cardinality. Nonnegativity is not needed for this comparison. -/
theorem sum_le_prefixMass {d : ℕ} (v : Fin d → ℝ) (hv : Antitone v)
    (J : Finset (Fin d)) : ∑ i ∈ J, v i ≤ prefixMass v J.card := by
  classical
  let P : Finset (Fin d) := univ.filter (fun i => (i : ℕ) < J.card)
  have hJd : J.card ≤ d := by simpa using card_le_univ J
  have hPcard : P.card = J.card := by
    simpa only [P, Fin.card_filter_val_lt, min_eq_right hJd]
  change (∑ i ∈ J, v i) ≤ ∑ i ∈ P, v i
  by_cases ht : J.card < d
  · let a : Fin d := ⟨J.card, ht⟩
    have hout : ∑ i ∈ J \ P, v i ≤ ((J \ P).card : ℝ) * v a := by
      calc
        _ ≤ ∑ _i ∈ J \ P, v a := by
          apply sum_le_sum
          intro i hi
          apply hv
          have hn := (mem_sdiff.mp hi).2
          change J.card ≤ i.val
          simpa only [P, mem_filter, mem_univ, true_and, not_lt] using hn
        _ = _ := by simp
    have hin : ((P \ J).card : ℝ) * v a ≤ ∑ i ∈ P \ J, v i := by
      calc
        _ = ∑ _i ∈ P \ J, v a := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          apply hv
          exact (mem_filter.mp (mem_sdiff.mp hi).1).2.le
    have hc : (J \ P).card = (P \ J).card := by
      have h1 := card_sdiff_add_card_inter J P
      have h2 := card_sdiff_add_card_inter P J
      rw [inter_comm P J] at h2
      omega
    have hj := sum_sdiff (f := v) (inter_subset_left : J ∩ P ⊆ J)
    have hp := sum_sdiff (f := v) (inter_subset_left : P ∩ J ⊆ P)
    simp only [sdiff_inter_self_left] at hj hp
    rw [inter_comm P J] at hp
    rw [hc] at hout
    linarith
  · have heq : P = univ := by
      ext i
      simp only [P, mem_filter, mem_univ, true_and, iff_true]
      omega
    have hJeq : J = univ := eq_univ_of_card J (by simpa using (show J.card = d by omega))
    rw [heq, hJeq]

/-- The paper's maximum over the positive prefix lengths of a sorted vector. -/
noncomputable def sortedPrefixLevel {d : ℕ} (hd : 0 < d) (v : Fin d → ℝ) (l : ℕ) : ℝ :=
  (Icc 1 d).sup' ⟨1, by simp; omega⟩
    (fun t => prefixMass v t / ((l : ℝ) + t))

/-- For nonnegative decreasing vectors, the subset and sorted-prefix
definitions of every water level are equal. -/
theorem level_eq_sortedPrefixLevel {d : ℕ} (hd : 0 < d) (v : Fin d → ℝ)
    (hv : Antitone v) (hn : ∀ i, 0 ≤ v i) (l : ℕ) :
    level v l = sortedPrefixLevel hd v l := by
  classical
  have hprefix (t : ℕ) (ht : t ≤ d) :
      prefixMass v t / ((l : ℝ) + t) ≤ level v l := by
    have h := ratio_le_level v l (univ.filter (fun i => (i : ℕ) < t))
    simpa only [prefixMass, Fin.card_filter_val_lt, min_eq_right ht] using h
  apply le_antisymm
  · apply sup'_le
    intro J _
    by_cases hJ : J.Nonempty
    · have hcard : J.card ∈ Icc 1 d :=
        mem_Icc.mpr ⟨hJ.card_pos, by simpa using card_le_univ J⟩
      exact (div_le_div_of_nonneg_right (sum_le_prefixMass v hv J) (by positivity)).trans
        (le_sup' (fun t => prefixMass v t / ((l : ℝ) + t)) hcard)
    · have hzero : 0 ≤ prefixMass v 1 / ((l : ℝ) + 1) := by
        apply div_nonneg
        · exact sum_nonneg (fun i _ => hn i)
        · positivity
      have hbound := le_sup' (fun t => prefixMass v t / ((l : ℝ) + t))
        (show 1 ∈ Icc 1 d by simp; omega)
      simp only [Nat.cast_one] at hbound
      rw [not_nonempty_iff_eq_empty.mp hJ]
      simp only [sum_empty, card_empty, Nat.cast_zero, add_zero, zero_div]
      exact hzero.trans hbound
  · apply sup'_le
    intro t ht
    exact hprefix t (mem_Icc.mp ht).2

/-- Some positive prefix attains the water level exactly. -/
theorem exists_prefix_attaining_level {d : ℕ} (hd : 0 < d) (v : Fin d → ℝ)
    (hv : Antitone v) (hn : ∀ i, 0 ≤ v i) (l : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ d ∧
      level v l = prefixMass v t / ((l : ℝ) + t) := by
  rw [level_eq_sortedPrefixLevel hd v hv hn l]
  obtain ⟨t, ht, heq⟩ := exists_mem_eq_sup' (s := Icc 1 d)
    ⟨1, by simp; omega⟩ (fun t => prefixMass v t / ((l : ℝ) + t))
  exact ⟨t, (mem_Icc.mp ht).1, (mem_Icc.mp ht).2, heq⟩

section Enumeration

variable {ι : Type*} [Fintype ι]

/-- A decreasing enumeration of all coordinates. Ties may be ordered arbitrarily. -/
noncomputable def decreasingEnumeration (v : ι → ℝ) : Fin (Fintype.card ι) ≃ ι :=
  (Tuple.sort (fun i : Fin (Fintype.card ι) =>
    (OrderDual.toDual (v ((Fintype.equivFin ι).symm i))))).trans (Fintype.equivFin ι).symm

/-- The decreasing enumeration orders the coordinate values as in the paper. -/
theorem antitone_decreasingEnumeration (v : ι → ℝ) :
    Antitone (v ∘ decreasingEnumeration v) := by
  exact Tuple.monotone_sort (fun i : Fin (Fintype.card ι) =>
    (OrderDual.toDual (v ((Fintype.equivFin ι).symm i))))

/-- The mass in the t largest coordinates, denoted S_t in the paper. -/
noncomputable def largestMass (v : ι → ℝ) (t : ℕ) : ℝ :=
  prefixMass (v ∘ decreasingEnumeration v) t

/-- No set of t coordinates exceeds the largest-t mass. -/
theorem sum_le_largestMass (v : ι → ℝ) (J : Finset ι) :
    ∑ i ∈ J, v i ≤ largestMass v J.card := by
  classical
  let e := decreasingEnumeration v
  let K := J.map e.symm.toEmbedding
  have hc : K.card = J.card := card_map _
  have hsum : ∑ i ∈ K, (v ∘ e) i = ∑ i ∈ J, v i := by
    simp [K]
  have h := sum_le_prefixMass (v ∘ e) (antitone_decreasingEnumeration v) K
  rw [hsum, hc] at h
  exact h

/-- The largest-t mass is achieved by a t-element set whenever t fits in the
coordinate space. This also identifies it independently of tie ordering. -/
theorem exists_subset_attaining_largestMass (v : ι → ℝ) (t : ℕ)
    (ht : t ≤ Fintype.card ι) :
    ∃ J : Finset ι, J.card = t ∧ ∑ i ∈ J, v i = largestMass v t := by
  classical
  let P : Finset (Fin (Fintype.card ι)) := univ.filter (fun i => i.val < t)
  refine ⟨P.map (decreasingEnumeration v).toEmbedding, ?_, ?_⟩
  · rw [card_map]
    simpa only [P, Fin.card_filter_val_lt, min_eq_right ht]
  · simp only [sum_map]
    rfl

/-- The original subset definition is exactly the paper's maximum of
S_t divided by l + t, over 1 ≤ t ≤ d. -/
theorem level_eq_largestPrefixMaximum (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hd : 0 < Fintype.card ι) (l : ℕ) :
    level v l = (Icc 1 (Fintype.card ι)).sup'
      ⟨1, by simp; omega⟩ (fun t => largestMass v t / ((l : ℝ) + t)) := by
  rw [← level_equiv (decreasingEnumeration v) v]
  exact level_eq_sortedPrefixLevel hd (v ∘ decreasingEnumeration v)
    (antitone_decreasingEnumeration v) (fun i => hv _) l

/-- In particular, some positive largest-prefix ratio attains every level. -/
theorem exists_largestPrefix_attaining_level (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hd : 0 < Fintype.card ι) (l : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ Fintype.card ι ∧
      level v l = largestMass v t / ((l : ℝ) + t) := by
  rw [← level_equiv (decreasingEnumeration v) v]
  exact exists_prefix_attaining_level hd (v ∘ decreasingEnumeration v)
    (antitone_decreasingEnumeration v) (fun i => hv _) l

end Enumeration

end ABCVoting.HarmonicEntropy

