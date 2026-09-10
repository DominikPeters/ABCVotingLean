import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Quadratic selection of a transportation matrix

At a matrix minimizing the sum of squared entries, every slack column is a row
maximum on its allowed edges, when lower bounds are constant along each row.
-/

namespace ABCVoting.Transportation

open Finset BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Transportation with fixed row sums and a common lower bound in each row. -/
def LowerFeasible (allowed : I → J → Prop) (r b : I → ℝ) (q : ℝ)
    (s : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ s i j) ∧
  (∀ i j, ¬allowed i j → s i j = 0) ∧
  (∀ i j, allowed i j → r i ≤ s i j) ∧
  (∀ i, ∑ j, s i j = b i) ∧
  (∀ j, ∑ i, s i j ≤ q)

lemma isClosed_lowerFeasible (allowed : I → J → Prop) (r b : I → ℝ) (q : ℝ) :
    IsClosed {s | LowerFeasible allowed r b q s} := by
  simp only [LowerFeasible, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

lemma isCompact_lowerFeasible (allowed : I → J → Prop) (r b : I → ℝ) (q : ℝ) :
    IsCompact {s | LowerFeasible allowed r b q s} := by
  apply (isCompact_Icc (a := (0 : I → J → ℝ)) (b := fun i _ => b i)).of_isClosed_subset
    (isClosed_lowerFeasible allowed r b q)
  intro s hs
  refine ⟨hs.1, ?_⟩
  intro i j
  change s i j ≤ b i
  rw [← hs.2.2.2.1 i]
  exact single_le_sum (fun j _ => hs.1 i j) (mem_univ j)

/-- The quadratic objective used to balance feasible transportation matrices. -/
noncomputable def transportSquareSum (s : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, (s i j) ^ 2

/-- At a quadratic minimizer, every slack column is largest in each row that
can pay it. This property does not depend on how the slack column is selected. -/
theorem slack_column_row_max_of_isMinOn
    {allowed : I → J → Prop} {r b : I → ℝ} {q : ℝ} {s : I → J → ℝ}
    (hs : LowerFeasible allowed r b q s)
    (hmin : IsMinOn transportSquareSum {t | LowerFeasible allowed r b q t} s)
    (c : J) (hc : (∑ i, s i c) < q) :
    ∀ i, allowed i c → ∀ d, allowed i d → s i d ≤ s i c := by
  classical
  intro i hic d hid
  by_contra hnot
  have hgap : s i c < s i d := lt_of_not_ge hnot
  have hcd : c ≠ d := by intro h; subst d; exact lt_irrefl _ hgap
  let δ := min ((s i d - s i c) / 2) ((q - ∑ i, s i c) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδgap : δ ≤ (s i d - s i c) / 2 := min_le_left _ _
  have hδcap : δ ≤ (q - ∑ i, s i c) / 2 := min_le_right _ _
  let t : I → J → ℝ := fun i' j =>
    s i' j + if i' = i then (if j = c then δ else 0) - (if j = d then δ else 0) else 0
  have htrow (i' : I) : ∑ j, t i' j = b i' := by
    by_cases hi : i' = i
    · subst i'
      simpa [t, sum_add_distrib, sum_sub_distrib] using hs.2.2.2.1 i
    · simpa [t, hi] using hs.2.2.2.1 i'
  have htcol (j : J) :
      ∑ i', t i' j = (∑ i', s i' j) +
        (if j = c then δ else 0) - (if j = d then δ else 0) := by
    simp [t, sum_add_distrib]
    ring
  have ht : LowerFeasible allowed r b q t := by
    refine ⟨?_, ?_, ?_, htrow, ?_⟩
    · intro i' j
      by_cases hi : i' = i
      · subst i'
        by_cases hj : j = c
        · subst j; simp [t, hcd]; linarith [hs.1 i c]
        · by_cases hd : j = d
          · subst j; simp [t, hj]; linarith [hs.1 i c]
          · simpa [t, hj, hd] using hs.1 i j
      · simpa [t, hi] using hs.1 i' j
    · intro i' j hij
      by_cases hi : i' = i
      · subst i'
        have hj : j ≠ c := by intro he; subst j; exact hij hic
        have hd : j ≠ d := by intro he; subst j; exact hij hid
        simpa [t, hj, hd] using hs.2.1 i j hij
      · simpa [t, hi] using hs.2.1 i' j hij
    · intro i' j hij
      by_cases hi : i' = i
      · subst i'
        by_cases hj : j = c
        · subst j; simp [t, hcd]; linarith [hs.2.2.1 i c hic]
        · by_cases hd : j = d
          · subst j; simp [t, hj]; linarith [hs.2.2.1 i c hic]
          · simpa [t, hj, hd] using hs.2.2.1 i j hij
      · simpa [t, hi] using hs.2.2.1 i' j hij
    · intro j
      rw [htcol]
      by_cases hj : j = c
      · subst j; simp [hcd]; linarith
      · by_cases hd : j = d
        · subst j; simp [hj]; linarith [hs.2.2.2.2 d]
        · simpa [hj, hd] using hs.2.2.2.2 j
  have hpoint (i' : I) (j : J) :
      (t i' j)^2 - (s i' j)^2 =
        if i' = i then
          (if j = c then 2 * s i c * δ + δ^2 else 0) +
          (if j = d then -2 * s i d * δ + δ^2 else 0)
        else 0 := by
    by_cases hi : i' = i
    · subst i'
      by_cases hj : j = c
      · subst j; simp [t, hcd]; ring
      · by_cases hd : j = d
        · subst j; simp [t, hj]; ring
        · simp [t, hj, hd]
    · simp [t, hi]
  have hdiff : transportSquareSum t - transportSquareSum s =
      2 * δ * (s i c - s i d + δ) := by
    simp only [transportSquareSum, ← sum_sub_distrib]
    simp_rw [hpoint]
    simp [sum_add_distrib]
    ring
  have hdecrease : transportSquareSum t < transportSquareSum s := by
    have hneg : s i c - s i d + δ < 0 := by linarith
    have := mul_neg_of_pos_of_neg (by positivity : 0 < 2 * δ) hneg
    linarith
  exact (not_lt_of_ge (hmin ht)) hdecrease

/-- A quadratic minimizer has a column no larger than the average column load;
when total supply is strictly below total capacity, that column is slack and
is largest along each of its allowed rows. -/
theorem exists_transport_average_slack_max
    (allowed : I → J → Prop) (r b : I → ℝ) (q : ℝ)
    (hne : {s | LowerFeasible allowed r b q s}.Nonempty)
    (htotal : (∑ i, b i) < (Fintype.card J : ℝ) * q) :
    ∃ s : I → J → ℝ, ∃ c : J,
      LowerFeasible allowed r b q s ∧
      (∑ i, s i c) ≤ (∑ i, b i) / Fintype.card J ∧
      (∑ i, s i c) < q ∧
      ∀ i, allowed i c → ∀ d, allowed i d → s i d ≤ s i c := by
  classical
  obtain ⟨s, hs, hmin⟩ := (isCompact_lowerFeasible allowed r b q).exists_isMinOn hne
    (show ContinuousOn transportSquareSum _ from (by unfold transportSquareSum; fun_prop))
  have hcols : (∑ j, ∑ i, s i j) < ∑ _j : J, q := by
    rw [sum_comm]
    simpa [hs.2.2.2.1] using htotal
  obtain ⟨c₀, _, _⟩ := exists_lt_of_sum_lt hcols
  haveI : Nonempty J := ⟨c₀⟩
  have hcard : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have havg : (∑ i, b i) / Fintype.card J < q := by
    apply (div_lt_iff₀ hcard).mpr
    simpa only [mul_comm] using htotal
  have hcols_le : (∑ j, ∑ i, s i j) ≤
      ∑ _j : J, (∑ i, b i) / Fintype.card J := by
    rw [sum_comm]
    simp only [hs.2.2.2.1, sum_const, nsmul_eq_mul, card_univ]
    rw [mul_div_cancel₀ _ hcard.ne']
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty hcols_le
  refine ⟨s, c, hs, hc, hc.trans_lt havg, ?_⟩
  exact slack_column_row_max_of_isMinOn hs hmin c (hc.trans_lt havg)

/-- In particular, a slack column with the row-maximum property exists. -/
theorem exists_transport_slack_max
    (allowed : I → J → Prop) (r b : I → ℝ) (q : ℝ)
    (hne : {s | LowerFeasible allowed r b q s}.Nonempty)
    (htotal : (∑ i, b i) < (Fintype.card J : ℝ) * q) :
    ∃ s : I → J → ℝ, ∃ c : J,
      LowerFeasible allowed r b q s ∧
      (∑ i, s i c) < q ∧
      ∀ i, allowed i c → ∀ d, allowed i d → s i d ≤ s i c := by
  obtain ⟨s, c, hs, _, hc, hmax⟩ := exists_transport_average_slack_max allowed r b q hne htotal
  exact ⟨s, c, hs, hc, hmax⟩

end ABCVoting.Transportation
