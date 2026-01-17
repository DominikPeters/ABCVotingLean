# DongLederer Hyperplane Plan

This file tracks the Lean plan for the hyperplane argument in the Dong–Lederer characterization,
following the paper closely while bridging the rational/real topology gap.

## Goal

Prove the disjointness of interiors for the paper-style winner regions
`winnerRegionRealHatC_paper`, then use this for the separating hyperplane lemma.

## Plan (current)

### Status update (latest progress)

Implemented in `Hyperplane.lean`:
- ℚ-convexity of `winnerRegionHatC` (new lemmas `winnerRegionHatC_*_pos`,
  `winnerRegionHatC_ratScale_pos`, `winnerRegionHatC_convex`).
- `convexHull` bridge: `winnerRegionHatC_convexHull_eq` and
  `mem_convexHull_winnerRegionHatC_iff_exists_fintype`.
- Real→rational coefficient transfer for convex combinations via a linear system
  and `exists_rat_nonneg_solution_of_real`:
  `mem_convexHull_winnerRegionHatC_of_mem_convexHull_toReal`, plus
  `mem_winnerRegionHatC_of_mem_convexHull_toReal`.

Remaining:
- A lemma that links `winnerRegionRealHatC_paper = closure (toRealVector '' …)` to
  the real convex hull (or otherwise shows that a point in
  `interior (winnerRegionRealHatC_paper …)` lies in `convexHull ℝ (toRealVector '' …)`).
- Use that lemma to conclude: rational point in the interior of
  `winnerRegionRealHatC_paper` lies in `winnerRegionHatC`.
- Finish the disjoint-interiors contradiction (paper’s argument) and propagate
  nonempty interiors across committees.

1) **Show ℚ‑convexity of `winnerRegionHatC`.**
   - Use `winnerRegionHatC_add`, `winnerRegionHatC_div_nat`, `winnerRegionHatC_natScale`,
     `winnerRegionHatC_ratScale_nat`.
   - Prove closure under rational convex combinations.

2) **Represent convex combinations using `convexHull`.**
   - Use `mem_convexHull_iff_exists_fintype` from Mathlib to get finite real convex
     combinations of points in `winnerRegionHatC`.

3) **Replace real coefficients by rational coefficients (Farkas/RationalCone).**
   - Encode the convex-combination constraints as a rational linear system:
     - One equation for `∑ w_i = 1`
     - Coordinate equations for `∑ w_i * r_i = v`
   - Apply `exists_rat_nonneg_solution_of_real` (from `RationalCone.lean` / `Duality`)
     to produce rational nonnegative coefficients.
   - Conclude rational convex combination.

4) **Conclude rational point in interior lies in `winnerRegionHatC`.**
   - Combine Steps 1–3 with:
     - `winnerRegionRealHatC_paper = closure (toRealVector '' winnerRegionHatC …)`
     - Openness of the interior to pick a rational point in the intersection.

5) **Finish disjoint‑interiors contradiction (paper’s argument).**
   - If `v` is rational in both interiors, then both committees are in `gHat v`.
   - Use non‑imposing to pick `A` with `f(A) = {W}`.
   - Use openness to find rational `λ ∈ (0,1)` with `(1-λ)v + λ v(A)` in the other region.
   - Apply consistency to derive the contradiction.

## Notes

- This plan avoids assuming any extra axiom about “rational points in interior of closure”.
- It matches the paper’s definition of `\bar R_i` via `winnerRegionRealHatC_paper`.

## Open technical choice (next step)

Three routes considered for the remaining “interior of closure → convexHull ℝ” bridge:
1) **Separation approach (preferred):** prove a lemma of the form
   `v ∈ interior (closure C) → v ∈ convexHull ℝ C` for convex `C` via
   `geometric_hahn_banach_point_closed` (available in Mathlib and already used in
   this file for separation of points from closed sets). This keeps the argument
   local and avoids extra topological lemmas.
2) **Specialize to `C = convexHull ℝ …` and show `interior (closure C) ⊆ C` directly**
   using the same separation idea but without stating a general lemma.
3) **Closed-convex-hull route:** use `closedConvexHull_eq_closure_convexHull` and
   then show rational points in `closedConvexHull` already lie in `convexHull`.

**Is “using separation” doable?** Yes. Mathlib has
`geometric_hahn_banach_point_closed` (imported already) for separating a point
from a closed convex set. The earlier `winnerRegionRealHatC_sep_point` proof is
a working template for the necessary contradiction argument.

### New finding (Route 1 challenge)

Route 1 requires a lemma of the form:
`Convex ℝ s → interior (closure s) ⊆ s` (or equivalently
`x ∈ interior (closure s) → x ∈ s` for convex `s`).

Mathlib does **not** currently provide this lemma; in fact,
`Mathlib/Analysis/LocallyConvex/Separation.lean` lists it explicitly as a TODO.
Available separation results (e.g. `geometric_hahn_banach_point_closed`) require
the set to be **closed** to separate a point outside it. For a non-closed convex
`s`, the standard separation argument needs an open convex neighborhood of the
point disjoint from `s`, which Mathlib does not provide as a ready-made lemma.

Why this matters here:
- `winnerRegionRealHatC_paper` is defined as `closure (toRealVector '' …)`.
  To conclude `v ∈ convexHull ℝ (toRealVector '' …)` from
  `v ∈ interior (winnerRegionRealHatC_paper …)`, we need a bridge from
  interior-of-closure to membership in a convex hull. The cleanest way is the
  missing lemma above.
- Without it, Route 1 requires a **local proof** of that lemma in our file,
  or a detour via other topological/convexity results.
