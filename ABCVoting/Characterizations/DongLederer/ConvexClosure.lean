import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

namespace DongLederer

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma convex_interior_closure_subset {s : Set E} (hs : Convex ℝ s) :
    interior (closure s) ⊆ s := by
  intro x hx
  by_cases hne : (interior s).Nonempty
  · have h := hs.interior_closure_eq_interior_of_nonempty_interior hne
    have hx' : x ∈ interior s := by simpa [h] using hx
    exact interior_subset hx'
  · have hconv_closure : Convex ℝ (closure s) := hs.closure
    have hspan_closure : affineSpan ℝ (closure s) = ⊤ :=
      (hconv_closure.interior_nonempty_iff_affineSpan_eq_top).1 ⟨x, hx⟩
    have hsubset : closure s ⊆ affineSpan ℝ s := by
      refine closure_minimal (subset_affineSpan ℝ s) (affineSpan ℝ s).closed_of_finiteDimensional
    have hspan_le : affineSpan ℝ (closure s) ≤ affineSpan ℝ s :=
      affineSpan_le_of_subset_coe hsubset
    have hspan_ge : affineSpan ℝ s ≤ affineSpan ℝ (closure s) :=
      affineSpan_mono ℝ (subset_closure : s ⊆ closure s)
    have hspan_eq : affineSpan ℝ (closure s) = affineSpan ℝ s :=
      le_antisymm hspan_le hspan_ge
    have hspan_s : affineSpan ℝ s = ⊤ := by
      simpa [hspan_eq] using hspan_closure
    have : (interior s).Nonempty :=
      (hs.interior_nonempty_iff_affineSpan_eq_top).2 hspan_s
    exact (hne this).elim

lemma convexHull_interior_closure_subset (s : Set E) :
    interior (closure (convexHull ℝ s)) ⊆ convexHull ℝ s := by
  exact convex_interior_closure_subset (s := convexHull ℝ s) (convex_convexHull ℝ s)

end DongLederer
