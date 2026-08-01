import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Duality.FarkasBasic

namespace DongLederer

open scoped Matrix

def toRealVec {I : Type*} (v : I → ℚ) : I → ℝ :=
  fun i => (v i : ℝ)

lemma exists_rat_nonneg_solution_of_real {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℚ) (b : I → ℚ)
    (h : ∃ x : J → ℝ, 0 ≤ x ∧
      (A.map (Rat.castHom ℝ)) *ᵥ x = fun i => (b i : ℝ)) :
    ∃ x : J → ℚ, 0 ≤ x ∧ A *ᵥ x = b := by
  classical
  let pR : Prop :=
    ∃ x : J → ℝ, 0 ≤ x ∧
      (A.map (Rat.castHom ℝ)) *ᵥ x = fun i => (b i : ℝ)
  let qR : Prop :=
    ∃ y : I → ℝ, 0 ≤ (A.map (Rat.castHom ℝ))ᵀ *ᵥ y ∧
      (fun i => (b i : ℝ)) ⬝ᵥ y < 0
  have hpR : pR := h
  have hneqR := equalityFarkas
    (A.map (Rat.castHom ℝ)) (fun i => (b i : ℝ))
  have hqR : ¬ qR := by
    intro hq
    apply hneqR
    apply propext
    exact ⟨fun _ => hq, fun _ => hpR⟩
  let pQ : Prop :=
    ∃ x : J → ℚ, 0 ≤ x ∧ A *ᵥ x = b
  let qQ : Prop :=
    ∃ y : I → ℚ, 0 ≤ (Aᵀ *ᵥ y) ∧ b ⬝ᵥ y < 0
  have hqQ : ¬ qQ := by
    intro hq
    rcases hq with ⟨y, hy, hdot⟩
    let yR : I → ℝ := fun i => (y i : ℝ)
    have hmap :
        (A.map (Rat.castHom ℝ))ᵀ *ᵥ yR = fun i => ((Aᵀ *ᵥ y) i : ℝ) := by
      funext i
      simpa [yR, Matrix.transpose_map, Function.comp_def] using
        (RingHom.map_mulVec (Rat.castHom ℝ) (Aᵀ) y i).symm
    have hy' : 0 ≤ (A.map (Rat.castHom ℝ))ᵀ *ᵥ yR := by
      intro i
      have hmap_i :
          ((A.map (Rat.castHom ℝ))ᵀ *ᵥ yR) i = ((Aᵀ *ᵥ y) i : ℝ) := by
        simpa using congrArg (fun f => f i) hmap
      have hyi : 0 ≤ (Aᵀ *ᵥ y) i := hy i
      rw [hmap_i]
      exact (Rat.cast_nonneg (K := ℝ)).2 hyi
    have hdot' : (fun i => (b i : ℝ)) ⬝ᵥ yR < 0 := by
      have hdot' : ((b ⬝ᵥ y : ℚ) : ℝ) < 0 := by
        simpa using (Rat.cast_lt (K := ℝ)).2 hdot
      have hdot_eq : (fun i => (b i : ℝ)) ⬝ᵥ yR = ((b ⬝ᵥ y : ℚ) : ℝ) := by
        simpa [yR, Function.comp_def] using
          (RingHom.map_dotProduct (Rat.castHom ℝ) b y).symm
      simpa [hdot_eq] using hdot'
    exact hqR ⟨yR, hy', hdot'⟩
  have hneqQ := equalityFarkas A b
  by_contra hpQ
  apply hneqQ
  apply propext
  refine ⟨?_, ?_⟩
  · intro hp
    exact False.elim (hpQ hp)
  · intro hq
    exact False.elim (hqQ hq)

def coneReal {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℚ) : Set (I → ℚ) :=
  {b | ∃ x : J → ℝ, 0 ≤ x ∧
    (A.map (Rat.castHom ℝ)) *ᵥ x = fun i => (b i : ℝ)}

def coneRat {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℚ) : Set (I → ℚ) :=
  {b | ∃ x : J → ℚ, 0 ≤ x ∧ A *ᵥ x = b}

lemma cone_real_eq_cone_rat {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℚ) :
    coneReal A = coneRat A := by
  ext b
  constructor
  · intro hb
    exact exists_rat_nonneg_solution_of_real A b hb
  · rintro ⟨x, hx, hAx⟩
    let xR : J → ℝ := fun j => (x j : ℝ)
    refine ⟨xR, ?_, ?_⟩
    · intro j
      exact (Rat.cast_nonneg (K := ℝ)).2 (hx j)
    · funext i
      have hAx_i := congrArg (fun f => f i) hAx
      have hmap := RingHom.map_mulVec (Rat.castHom ℝ) A x i
      calc
        ((A.map (Rat.castHom ℝ)) *ᵥ xR) i =
            (Rat.castHom ℝ) ((A *ᵥ x) i) := by
              simpa [xR, Function.comp_def] using hmap.symm
        _ = (b i : ℝ) := by
              simpa [hAx_i]

lemma mem_span_toReal_of_mem_span {I : Type*} [Fintype I] {s : Set (I → ℚ)} {b : I → ℚ} :
    toRealVec b ∈ PointedCone.hull ℝ (toRealVec '' s) →
      b ∈ PointedCone.hull ℚ s := by
  classical
  intro hb
  have hb' :
      toRealVec b ∈ Submodule.span {r : ℝ // 0 ≤ r} (toRealVec '' s) := by
    simpa [PointedCone.hull] using hb
  rcases (Submodule.mem_span_image_iff_exists_fun (R := {r : ℝ // 0 ≤ r})
      (v := fun q : I → ℚ => toRealVec q) (x := toRealVec b) (s := s)).1 hb' with
    ⟨t, ht, c, hsum⟩
  let A : Matrix I t ℚ := fun i j => (j : I → ℚ) i
  let xR : t → ℝ := fun j => (c j).1
  have hxR : 0 ≤ xR := by
    intro j
    exact (c j).2
  have hAxR : (A.map (Rat.castHom ℝ)) *ᵥ xR = fun i => (b i : ℝ) := by
    funext i
    have hsum_i := congrArg (fun v => v i) hsum
    have hsum_i' :
        (∑ j : t, (c j).1 * ((j.1 : I → ℚ) i : ℝ)) = (b i : ℝ) := by
      simpa [toRealVec, Fintype.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul, smul_eq_mul] using hsum_i
    have hsum_i'' :
        (∑ j : t, ((j.1 : I → ℚ) i : ℝ) * (c j).1) = (b i : ℝ) := by
      simpa [mul_comm] using hsum_i'
    simpa [A, xR, Matrix.mulVec, dotProduct] using hsum_i''
  rcases exists_rat_nonneg_solution_of_real A b ⟨xR, hxR, hAxR⟩ with ⟨xQ, hxQ, hAxQ⟩
  have hspan_range :
      b ∈ Submodule.span {r : ℚ // 0 ≤ r} (Set.range (fun j : t => (j : I → ℚ))) := by
    refine (Submodule.mem_span_range_iff_exists_fun (R := {r : ℚ // 0 ≤ r})
        (v := fun j : t => (j : I → ℚ)) (x := b)).2 ?_
    refine ⟨fun j => ⟨xQ j, hxQ j⟩, ?_⟩
    ext i
    have hAxQ_i := congrArg (fun v => v i) hAxQ
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hAxQ_i
  have hrange : Set.range (fun j : t => (j : I → ℚ)) = (t : Set (I → ℚ)) := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact j.property
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
  have hspan_t : b ∈ Submodule.span {r : ℚ // 0 ≤ r} (t : Set (I → ℚ)) := by
    simpa [hrange] using hspan_range
  have hspan_s : b ∈ Submodule.span {r : ℚ // 0 ≤ r} s := (Submodule.span_mono ht) hspan_t
  simpa [PointedCone.hull] using hspan_s

end DongLederer
