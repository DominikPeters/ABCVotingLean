import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Duality.FarkasBasic

/-!
# Transportation with prescribed supplies and bounded capacities

The statements in this file concern a finite bipartite relation. They do not
refer to elections, committees, or any notion of stability.
-/

namespace ABCVoting.Transportation

open Finset BigOperators MeasureTheory

variable {I J : Type*} [Fintype I] [Fintype J]

/-- At each threshold, the mass on the left is bounded by the mass on the right.
Integrating the finite step functions gives the corresponding weighted bound. -/
lemma weighted_sum_le_of_thresholds
    (a w : I → ℝ) (b c : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ t : ℝ, 0 < t →
      (∑ i with t ≤ a i, w i) ≤ ∑ j with t ≤ b j, c j) :
    ∑ i, a i * w i ≤ ∑ j, b j * c j := by
  classical
  let step (x w : ℝ) := (Set.Ioc 0 x).indicator (fun _ : ℝ => w)
  have hint (x w : ℝ) : Integrable (step x w) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by simp)
  have hval (x w : ℝ) (hx : 0 ≤ x) : (∫ t, step x w t) = x * w := by
    simp [step, Real.volume_real_Ioc_of_le hx]
  have hpoint (t : ℝ) : (∑ i, step (a i) (w i) t) ≤ ∑ j, step (b j) (c j) t := by
    by_cases ht : 0 < t
    · simpa [step, Set.indicator, Set.mem_Ioc, ht, sum_filter] using h t ht
    · simp [step, Set.mem_Ioc, ht]
  have hi := integral_mono
    (integrable_finsetSum univ (fun i _ => hint (a i) (w i)))
    (integrable_finsetSum univ (fun j _ => hint (b j) (c j))) hpoint
  rw [integral_finsetSum _ (fun i _ => hint (a i) (w i)),
      integral_finsetSum _ (fun j _ => hint (b j) (c j))] at hi
  simpa only [hval _ _ (ha _), hval _ _ (hb _)] using hi

open Classical in
/-- The cut condition for sending every supply along the allowed edges.
A source whose entire neighborhood lies in `S` must send its supply into `S`.
In particular, the empty cut accounts for sources with no allowed destination. -/
def CutCondition (allowed : I → J → Prop) (supply : I → ℝ) (capacity : J → ℝ) : Prop :=
  ∀ S : Finset J,
    (∑ i with ∀ j, allowed i j → j ∈ S, supply i) ≤ ∑ j ∈ S, capacity j

/-- Cut inequalities imply the inequalities needed to exclude a Farkas witness. -/
lemma weighted_le_of_cutCondition
    (allowed : I → J → Prop) (supply : I → ℝ) (capacity : J → ℝ)
    (hs : ∀ i, 0 ≤ supply i)
    (hcut : CutCondition allowed supply capacity)
    (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hab : ∀ i j, allowed i j → a i ≤ b j) :
    ∑ i, a i * supply i ≤ ∑ j, b j * capacity j := by
  classical
  apply weighted_sum_le_of_thresholds a supply b capacity ha hb
  intro t ht
  let S : Finset J := univ.filter (fun j => t ≤ b j)
  calc
    (∑ i with t ≤ a i, supply i) ≤
        ∑ i with ∀ j, allowed i j → j ∈ S, supply i := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        intro j hij
        exact mem_filter.mpr ⟨mem_univ j, hi.trans (hab i j hij)⟩
      · intro i _ _
        exact hs i
    _ ≤ ∑ j ∈ S, capacity j := hcut S

/-- A nonnegative matrix on the allowed edges can meet every supply from below
while respecting the capacities. The next theorem trims any excess in its rows. -/
lemma exists_transport_ge
    (allowed : I → J → Prop) (supply : I → ℝ) (capacity : J → ℝ)
    (hs : ∀ i, 0 ≤ supply i)
    (hcut : CutCondition allowed supply capacity) :
    ∃ f : I → J → ℝ,
      (∀ i j, 0 ≤ f i j) ∧
      (∀ i j, ¬allowed i j → f i j = 0) ∧
      (∀ i, supply i ≤ ∑ j, f i j) ∧
      (∀ j, ∑ i, f i j ≤ capacity j) := by
  classical
  let A : Matrix (I ⊕ J) (I × J) ℝ := fun r e =>
    if r = Sum.inl e.1 then -(if allowed e.1 e.2 then 1 else 0)
    else if r = Sum.inr e.2 then (if allowed e.1 e.2 then 1 else 0) else 0
  let B : I ⊕ J → ℝ := Sum.elim (fun i => -supply i) capacity
  have hno : ¬∃ y : I ⊕ J → ℝ, 0 ≤ y ∧ 0 ≤ (Matrix.mulVec A.transpose y) ∧ dotProduct B y < 0 := by
    rintro ⟨y, hy, hAy, hneg⟩
    have hab : ∀ i j, allowed i j → y (Sum.inl i) ≤ y (Sum.inr j) := by
      intro i j hij
      have h := hAy (i, j)
      simpa [A, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
        Fintype.sum_sum_type, hij, sub_eq_add_neg, add_comm] using h
    have hw := weighted_le_of_cutCondition allowed supply capacity hs hcut
      (fun i => y (Sum.inl i)) (fun j => y (Sum.inr j))
      (fun i => hy (Sum.inl i)) (fun j => hy (Sum.inr j)) hab
    have heq : dotProduct B y =
        (∑ j, y (Sum.inr j) * capacity j) - ∑ i, y (Sum.inl i) * supply i := by
      simp [dotProduct, B, Fintype.sum_sum_type, mul_comm, sum_neg_distrib]
      ring
    rw [heq] at hneg
    linarith
  have hex : ∃ x : I × J → ℝ, 0 ≤ x ∧ (Matrix.mulVec A x) ≤ B := by
    by_contra hn
    exact inequalityFarkas A B (propext ⟨fun h => (hn h).elim, fun h => (hno h).elim⟩)
  obtain ⟨x, hx, hAx⟩ := hex
  let f : I → J → ℝ := fun i j => if allowed i j then x (i, j) else 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ite_nonneg (hx (i, j)) le_rfl
  · intro i j hij
    simp [f, hij]
  · intro i
    have hi := hAx (Sum.inl i)
    simpa [A, B, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      f, ite_mul, sum_neg_distrib] using hi
  · intro j
    have hj := hAx (Sum.inr j)
    simpa [A, B, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      f, ite_mul] using hj

/-- Every supply can be sent along allowed edges, within the destination
capacities, if all cut inequalities hold. -/
theorem exists_transport
    (allowed : I → J → Prop) (supply : I → ℝ) (capacity : J → ℝ)
    (hs : ∀ i, 0 ≤ supply i)
    (hcut : CutCondition allowed supply capacity) :
    ∃ f : I → J → ℝ,
      (∀ i j, 0 ≤ f i j) ∧
      (∀ i j, ¬allowed i j → f i j = 0) ∧
      (∀ i, ∑ j, f i j = supply i) ∧
      (∀ j, ∑ i, f i j ≤ capacity j) := by
  classical
  obtain ⟨f, hf, hsupport, hrow, hcol⟩ := exists_transport_ge allowed supply capacity hs hcut
  let scale : I → ℝ := fun i => supply i / ∑ j, f i j
  have hscale0 (i : I) : 0 ≤ scale i :=
    div_nonneg (hs i) (sum_nonneg (fun j _ => hf i j))
  have hscale1 (i : I) : scale i ≤ 1 := by
    apply div_le_one_of_le₀ (hrow i)
    exact sum_nonneg (fun j _ => hf i j)
  refine ⟨fun i j => scale i * f i j, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact mul_nonneg (hscale0 i) (hf i j)
  · intro i j hij
    simp [hsupport i j hij]
  · intro i
    rw [← mul_sum]
    change (supply i / ∑ j, f i j) * (∑ j, f i j) = supply i
    by_cases hz : (∑ j, f i j) = 0
    · have hs0 : supply i = 0 := le_antisymm (by simpa [hz] using hrow i) (hs i)
      simp [hs0]
    · exact div_mul_cancel₀ _ hz
  · intro j
    apply le_trans (sum_le_sum (fun i _ => ?_)) (hcol j)
    exact mul_le_of_le_one_left (hf i j) (hscale1 i)

end ABCVoting.Transportation
