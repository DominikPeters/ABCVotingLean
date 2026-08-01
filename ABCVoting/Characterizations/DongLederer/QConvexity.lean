import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace DongLederer

open Set

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E]

lemma convex_closure_of_convex_rat {s : Set E} (hs : Convex ℚ s) :
    Convex ℝ (closure s) := by
  refine (convex_iff_add_mem).2 ?_
  intro x hx y hy a b ha hb hab
  have hcombo :
      ∀ s1 ∈ s, ∀ s2 ∈ s, a • s1 + b • s2 ∈ closure s := by
    intro s1 hs1 s2 hs2
    let g : ℝ → E := fun r => r • s1 + (1 - r) • s2
    set Q : Set ℝ :=
      Set.range (fun q : {q : ℚ // 0 ≤ q ∧ q ≤ 1} => (q : ℝ))
    have hQmem : a ∈ closure Q := by
      have ha1 : a ≤ 1 := by linarith
      refine Metric.mem_closure_iff.2 ?_
      intro ε hε
      have hlt1 : max (0 : ℝ) (a - ε) < 1 := by
        refine max_lt_iff.2 ?_
        exact ⟨by linarith, by linarith [ha1]⟩
      have hlt2 : max (0 : ℝ) (a - ε) < a + ε := by
        refine max_lt_iff.2 ?_
        exact ⟨by linarith, by linarith⟩
      have hlt : max (0 : ℝ) (a - ε) < min (1 : ℝ) (a + ε) :=
        lt_min_iff.2 ⟨hlt1, hlt2⟩
      obtain ⟨q, hq⟩ := exists_rat_btwn hlt
      have hq0 : (0 : ℝ) ≤ q := by
        exact le_trans (le_max_left _ _) (le_of_lt hq.1)
      have hq1 : (q : ℝ) ≤ 1 := by
        exact le_trans (le_of_lt hq.2) (min_le_left _ _)
      have hq' : (0 : ℚ) ≤ q ∧ q ≤ 1 := by
        refine ⟨?_, ?_⟩
        · exact (Rat.cast_le (K := ℝ)).1 (by simpa using hq0)
        · exact (Rat.cast_le (K := ℝ)).1 (by simpa using hq1)
      let q' : {q : ℚ // 0 ≤ q ∧ q ≤ 1} := ⟨q, hq'⟩
      refine ⟨q', ?_, ?_⟩
      · exact ⟨q', rfl⟩
      · have hqleft : (a - ε : ℝ) < q :=
          lt_of_le_of_lt (le_max_right _ _) hq.1
        have hqright : (q : ℝ) < a + ε :=
          lt_of_lt_of_le hq.2 (min_le_right _ _)
        have hqabs : |(q : ℝ) - a| < ε := by
          have h1 : -(ε : ℝ) < (q : ℝ) - a := by linarith [hqleft]
          have h2 : (q : ℝ) - a < ε := by linarith [hqright]
          exact (abs_lt).2 ⟨h1, h2⟩
        simpa [Real.dist_eq, abs_sub_comm] using hqabs
    have hmap : MapsTo g Q (closure s) := by
      intro r hr
      rcases hr with ⟨q, rfl⟩
      rcases q.property with ⟨hq0, hq1⟩
      have hq0' : 0 ≤ (q : ℚ) := hq0
      have hq1' : 0 ≤ (1 - (q : ℚ)) := by
        have : (q : ℚ) ≤ 1 := hq1
        linarith
      have hqsum : (q : ℚ) + (1 - (q : ℚ)) = 1 := by ring
      have hmem :
          (q : ℚ) • s1 + (1 - (q : ℚ)) • s2 ∈ s :=
        hs hs1 hs2 hq0' hq1' hqsum
      have hqsmul1 : ((q : ℝ) • s1) = (q : ℚ) • s1 := by
        simpa using (Rat.cast_smul_eq_qsmul (R := ℝ) (q := q) (x := s1))
      have hqsmul2 :
          ((1 - (q : ℝ)) • s2) = (1 - (q : ℚ)) • s2 := by
        have hcast : (1 - (q : ℝ)) = ((1 - q : ℚ) : ℝ) := by
          norm_cast
        rw [hcast]
        simpa using
          (Rat.cast_smul_eq_qsmul (R := ℝ) (q := (1 - q : ℚ)) (x := s2))
      have hmem' : g (q : ℝ) ∈ closure s := by
        have : g (q : ℝ) = (q : ℚ) • s1 + (1 - (q : ℚ)) • s2 := by
          dsimp [g]
          rw [hqsmul1, hqsmul2]
        exact subset_closure (by simpa [this] using hmem)
      simpa using hmem'
    have hcont : Continuous g := by
      have h1 : Continuous fun r : ℝ => r • s1 := (continuous_id.smul continuous_const)
      have h2 : Continuous fun r : ℝ => (1 - r) • s2 := by
        exact (continuous_const.sub continuous_id).smul continuous_const
      simpa [g] using h1.fun_add h2
    have hmem : g a ∈ closure (closure s) :=
      map_mem_closure (f := g) (s := Q) (t := closure s) hcont hQmem hmap
    have hb1 : b = 1 - a := by linarith
    simpa [closure_closure, g, hb1, hab] using hmem
  have hcont :
      Continuous fun p : E × E => a • p.1 + b • p.2 := by
    have h1 : Continuous fun p : E × E => a • p.1 :=
      (continuous_const.smul continuous_fst)
    have h2 : Continuous fun p : E × E => b • p.2 :=
      (continuous_const.smul continuous_snd)
    simpa using h1.fun_add h2
  have hmem :
      a • x + b • y ∈ closure (closure s) := by
    have hmap :
        ∀ s1 ∈ s, ∀ s2 ∈ s, a • s1 + b • s2 ∈ closure s := hcombo
    exact map_mem_closure₂ (f := fun u v => a • u + b • v)
      (s := s) (t := s) (u := closure s) hcont hx hy hmap
  simpa using hmem

end DongLederer
