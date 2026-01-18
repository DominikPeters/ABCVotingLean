import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.RingHom

import ABCVoting.Characterizations.DongLederer.ConvexClosure
import ABCVoting.Characterizations.DongLederer.Convexity
import ABCVoting.Characterizations.DongLederer.Domain
import ABCVoting.Characterizations.DongLederer.QConvexity
import ABCVoting.Characterizations.DongLederer.RationalCone

namespace DongLederer

open Profile
open scoped Pointwise Matrix

variable {C : Type*} [DecidableEq C]

abbrev VectorR (C : Type*) := Finset C → ℝ

def toRealVector (v : Vector C) : VectorR C :=
  fun A => (v A : ℝ)

def permuteVectorR (τ : Equiv.Perm C) (v : VectorR C) : VectorR C :=
  fun A => v (A.image τ.symm)

lemma permuteVectorR_symm (τ : Equiv.Perm C) (v : VectorR C) :
    permuteVectorR τ.symm (permuteVectorR τ v) = v := by
  funext A
  simp [permuteVectorR, Finset.image_image]

lemma permuteVectorR_toRealVector (τ : Equiv.Perm C) (v : Vector C) :
    permuteVectorR τ (toRealVector v) = toRealVector (permuteVector τ v) := by
  funext A
  simp [permuteVectorR, permuteVector, toRealVector]

noncomputable def permuteVectorR_homeomorph (τ : Equiv.Perm C) :
    VectorR C ≃ₜ VectorR C :=
  Homeomorph.piCongrLeft (Y := fun _ : Finset C => ℝ) (Equiv.finsetCongr τ)

lemma permuteVectorR_homeomorph_apply (τ : Equiv.Perm C) (v : VectorR C) :
    permuteVectorR_homeomorph (C := C) τ v = permuteVectorR τ v := by
  funext A
  have h :=
    Homeomorph.piCongrLeft_apply_apply (Y := fun _ : Finset C => ℝ)
      (e := Equiv.finsetCongr τ) (x := v) (i := (Equiv.finsetCongr τ).symm A)
  simpa [permuteVectorR_homeomorph, permuteVectorR, Equiv.finsetCongr_symm,
    Equiv.finsetCongr_apply, Finset.map_eq_image, Finset.image_image, Function.comp] using h

noncomputable def permuteVectorR_linear (τ : Equiv.Perm C) : VectorR C →ₗ[ℝ] VectorR C :=
  (LinearEquiv.piCongrLeft ℝ (fun _ : Finset C => ℝ) (Equiv.finsetCongr τ)).toLinearMap

lemma permuteVectorR_linear_apply (τ : Equiv.Perm C) (v : VectorR C) :
    permuteVectorR_linear (C := C) τ v = permuteVectorR τ v := by
  funext A
  have h :=
    Equiv.piCongrLeft_apply_apply (P := fun _ : Finset C => ℝ) (e := Equiv.finsetCongr τ)
      (f := v) (a := (Equiv.finsetCongr τ).symm A)
  simpa [permuteVectorR_linear, permuteVectorR, Equiv.finsetCongr_symm,
    Equiv.finsetCongr_apply, Finset.map_eq_image, Finset.image_image, Function.comp] using h

/-- Winner region with a fixed candidate set. -/
def winnerRegionRatC (f : Rule ℕ C) (cand : Finset C) (W : Finset C) : Set (Vector C) :=
  {v | ∃ P : Profile ℕ C, P.candidates = cand ∧ profileVectorRat P = v ∧ W ∈ f P}

/-- Rational winner region via the `gHat` extension. -/
def winnerRegionHatC (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) : Set (Vector C) :=
  {v | ∃ hzero : IsBallotVector cand v, W ∈ gHat f cand v hzero hne}

def CommitteesC (cand : Finset C) (k : ℕ) : Finset (Finset C) :=
  cand.powerset.filter (fun W => W.card = k)

omit [DecidableEq C] in
lemma mem_CommitteesC_iff {C : Type*} {cand W : Finset C} {k : ℕ} :
    W ∈ CommitteesC cand k ↔ W ⊆ cand ∧ W.card = k := by
  classical
  constructor
  · intro hW
    have hW' := Finset.mem_filter.mp hW
    exact ⟨Finset.mem_powerset.mp hW'.1, hW'.2⟩
  · rintro ⟨hsub, hcard⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcard⟩

def winnerRegionRealHatC (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) : Set (VectorR C) :=
  closure (toRealVector '' winnerRegionHatC f cand W hne)

lemma winnerRegionRealHatC_closed (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) :
    IsClosed (winnerRegionRealHatC f cand W hne) := by
  simpa [winnerRegionRealHatC] using
    (isClosed_closure :
      IsClosed (closure (toRealVector '' winnerRegionHatC f cand W hne)))

lemma mem_winnerRegionHatC (f : Rule ℕ C) (k : ℕ) (P : Profile ℕ C) (W : Finset C)
    (hW : W ∈ f P) (hbc : Rule.BallotCountInvariant f P.candidates)
    (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f) (hwf : Rule.WellFormed f k) :
    profileVectorRat P ∈
      winnerRegionHatC f P.candidates W (ballotSpaceC_nonempty_of_profile P) := by
  have hEq :=
    gHat_profileVectorRat (f := f) (k := k) (P := P) (hbc := hbc) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hwf := hwf)
  refine ⟨profileVectorRat_ballotSpace_zero P, ?_⟩
  simpa [hEq] using hW

lemma winnerRegionHatC_add (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand)
    (hwf : Rule.WellFormed f k) (v1 v2 : Vector C) :
    v1 ∈ winnerRegionHatC f cand W hne →
      v2 ∈ winnerRegionHatC f cand W hne →
        v1 + v2 ∈ winnerRegionHatC f cand W hne := by
  rintro ⟨hzero1, hW1⟩ ⟨hzero2, hW2⟩
  have hinter : (gHat f cand v1 hzero1 hne ∩ gHat f cand v2 hzero2 hne).Nonempty := by
    exact ⟨W, Finset.mem_inter.mpr ⟨hW1, hW2⟩⟩
  have hEq :=
    gHat_consistent (f := f) (cand := cand) (k := k) (q1 := v1) (q2 := v2)
      (hzero1 := hzero1) (hzero2 := hzero2) (hne := hne) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) hinter
  refine ⟨by
      intro A hA
      simp [hzero1 A hA, hzero2 A hA], ?_⟩
  have hW' : W ∈ gHat f cand v1 hzero1 hne ∩ gHat f cand v2 hzero2 hne :=
    Finset.mem_inter.mpr ⟨hW1, hW2⟩
  simpa [hEq] using hW'

lemma winnerRegionHatC_natScale (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand)
    (hwf : Rule.WellFormed f k) (v : Vector C) :
    v ∈ winnerRegionHatC f cand W hne →
      ∀ n, scaleVectorQ (n + 1) v ∈ winnerRegionHatC f cand W hne := by
  intro hv n
  rcases hv with ⟨hzero, hW⟩
  have hEq :=
    gHat_natScale (f := f) (cand := cand) (k := k) (q := v) (hzero := hzero)
      (hne := hne) (n := n + 1) (hn := Nat.succ_pos _) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
  refine ⟨by
      intro A hA
      simp [scaleVectorQ, hzero A hA], ?_⟩
  simpa [hEq] using hW

lemma winnerRegionHatC_div_nat (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) (v : Vector C)
    (hv : v ∈ winnerRegionHatC f cand W hne) (n : ℕ) :
    ((1 / (n + 1 : ℚ)) • v) ∈ winnerRegionHatC f cand W hne := by
  rcases hv with ⟨hzero, hW⟩
  set q : Vector C := (1 / (n + 1 : ℚ)) • v
  have hzero' : IsBallotVector cand q := by
    intro A hA
    simp [q, hzero A hA]
  have hscale : scaleVectorQ (n + 1) q = v := by
    funext A
    have hne : (n + 1 : ℚ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    simp [q, scaleVectorQ, div_eq_mul_inv, hne]
  have hEq :=
    gHat_natScale (f := f) (cand := cand) (k := k) (q := q) (hzero := hzero')
      (hne := hne) (n := n + 1) (hn := Nat.succ_pos _) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hEq' :
      gHat f cand v hzero hne = gHat f cand q hzero' hne := by
    simpa [hscale] using hEq
  have hW' : W ∈ gHat f cand q hzero' hne := by
    simpa [hEq'] using hW
  exact ⟨hzero', hW'⟩

lemma winnerRegionHatC_ratScale_nat (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) (v : Vector C)
    (hv : v ∈ winnerRegionHatC f cand W hne) (m n : ℕ) :
    (((m + 1 : ℚ) / (n + 1)) • v) ∈ winnerRegionHatC f cand W hne := by
  have hv' :=
    winnerRegionHatC_div_nat (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (v := v) hv n
  have hv'' :=
    winnerRegionHatC_natScale (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (v := (1 / (n + 1 : ℚ)) • v) hv' m
  have hscale :
      scaleVectorQ (m + 1) ((n + 1 : ℚ)⁻¹ • v) =
        ((m + 1 : ℚ) * (n + 1 : ℚ)⁻¹) • v := by
    funext A
    simp [scaleVectorQ, mul_left_comm, mul_comm]
  simpa [div_eq_mul_inv, hscale] using hv''

lemma winnerRegionHatC_natScale_pos (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) (v : Vector C)
    (hv : v ∈ winnerRegionHatC f cand W hne) (n : ℕ) (hn : 0 < n) :
    scaleVectorQ n v ∈ winnerRegionHatC f cand W hne := by
  have hv' :=
    winnerRegionHatC_natScale (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (v := v) hv (n - 1)
  have hn' : n - 1 + 1 = n := by
    exact Nat.sub_add_cancel (Nat.succ_le_iff.mp hn)
  simpa [hn'] using hv'

lemma winnerRegionHatC_div_nat_pos (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) (v : Vector C)
    (hv : v ∈ winnerRegionHatC f cand W hne) (n : ℕ) (hn : 0 < n) :
    ((1 / (n : ℚ)) • v) ∈ winnerRegionHatC f cand W hne := by
  have hv' :=
    winnerRegionHatC_div_nat (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (v := v) hv (n - 1)
  have hn' : (↑(n - 1) + 1 : ℚ) = n := by
    norm_cast
    exact Nat.sub_add_cancel (Nat.succ_le_iff.mp hn)
  simpa [hn'] using hv'

lemma winnerRegionHatC_ratScale_pos (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) (v : Vector C)
    (hv : v ∈ winnerRegionHatC f cand W hne) (r : ℚ) (hr : 0 < r) :
    (r • v) ∈ winnerRegionHatC f cand W hne := by
  classical
  have hnumpos : 0 < r.num := (Rat.num_pos).2 hr
  have hdenpos : 0 < r.den := r.pos
  set m : ℕ := Int.toNat r.num
  set n : ℕ := r.den
  have hmpos : 0 < m := by
    have hnum_nonneg : 0 ≤ r.num := le_of_lt hnumpos
    have hnum_eq : (Int.ofNat m) = r.num := by
      simpa [m] using (Int.toNat_of_nonneg hnum_nonneg).symm
    have hmpos' : (0 : ℤ) < Int.ofNat m := by
      rw [hnum_eq]
      exact hnumpos
    have hmpos'' : Int.ofNat 0 < Int.ofNat m := by
      simpa using hmpos'
    exact (Int.ofNat_lt.mp hmpos'')
  have hnpos : 0 < n := hdenpos
  have hrat :
      r = (m : ℚ) / (n : ℚ) := by
    have hnum_nonneg : 0 ≤ r.num := le_of_lt hnumpos
    have hnum_eq : (Int.ofNat m) = r.num := by
      simpa [m] using (Int.toNat_of_nonneg hnum_nonneg).symm
    have hnum_eq' : (m : ℚ) = (r.num : ℚ) := by
      exact_mod_cast hnum_eq
    have : r = (r.num : ℚ) / (r.den : ℚ) := by
      simpa [Rat.num_div_den] using (r.num_div_den).symm
    simpa [hnum_eq', n] using this
  have hv' :=
    winnerRegionHatC_div_nat_pos (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (v := v) hv n hnpos
  have hv'' :=
    winnerRegionHatC_natScale_pos (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (v := (1 / (n : ℚ)) • v) hv' m hmpos
  have hscale :
      scaleVectorQ m ((n : ℚ)⁻¹ • v) = ((m : ℚ) / (n : ℚ)) • v := by
    funext A
    simp [scaleVectorQ, div_eq_mul_inv, mul_comm, mul_assoc]
  simpa [hrat, hscale] using hv''

lemma winnerRegionHatC_convex (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    Convex ℚ (winnerRegionHatC f cand W hne) := by
  intro v1 hv1 v2 hv2 a b ha hb hab
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hv2
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simpa [hb0, ha1] using hv1
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hv1' :=
    winnerRegionHatC_ratScale_pos (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (v := v1) hv1 a ha_pos
  have hv2' :=
    winnerRegionHatC_ratScale_pos (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (v := v2) hv2 b hb_pos
  simpa using
    (winnerRegionHatC_add (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (v1 := a • v1) (v2 := b • v2) hv1' hv2')

lemma winnerRegionHatC_convexHull_eq (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (W : Finset C) (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    convexHull ℚ (winnerRegionHatC f cand W hne) = winnerRegionHatC f cand W hne := by
  simpa using
    (convexHull_eq_self (𝕜 := ℚ) (s := winnerRegionHatC f cand W hne)).2
      (winnerRegionHatC_convex (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
        (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf))

lemma mem_convexHull_winnerRegionHatC_iff_exists_fintype (f : Rule ℕ C) (cand : Finset C)
    (W : Finset C) (hne : (ballotSpaceC cand).Nonempty) (v : Vector C) :
    v ∈ convexHull ℚ (winnerRegionHatC f cand W hne) ↔
      ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℚ) (z : ι → Vector C),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ winnerRegionHatC f cand W hne) ∧
          ∑ i, w i • z i = v := by
  simpa using
    (mem_convexHull_iff_exists_fintype (R := ℚ)
      (s := winnerRegionHatC f cand W hne) (x := v))

lemma winnerRegionHatC_neutral (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (τ : Equiv.Perm C)
    (hwf : Rule.WellFormed f k) (v : Vector C) :
    v ∈ winnerRegionHatC f cand W hne →
      permuteVector τ v ∈
        winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
          (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  rintro ⟨hzero, hW⟩
  have hEq :=
    gHat_neutral (f := f) (cand := cand) (k := k) (q := v)
      (hzero := hzero) (hne := hne) (τ := τ) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  refine ⟨IsBallotVector.permute (cand := cand) (τ := τ) (q := v) hzero, ?_⟩
  have hW' : permuteCommittee τ W ∈ permuteCommittees τ (gHat f cand v hzero hne) := by
    exact Finset.mem_image_of_mem _ hW
  simpa [hEq] using hW'

lemma permuteVector_symm (τ : Equiv.Perm C) (v : Vector C) :
    permuteVector τ.symm (permuteVector τ v) = v := by
  funext A
  simp [permuteVector, Finset.image_image]

lemma gHat_eq_of_hne' (f : Rule ℕ C) (cand : Finset C) (k : ℕ) (q : Vector C)
    (hzero : IsBallotVector cand q) (hne1 hne2 : (ballotSpaceC cand).Nonempty)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gHat f cand q hzero hne1 = gHat f cand q hzero hne2 := by
  classical
  let rep := Classical.choice (RatRep.exists_of_support (cand := cand) (q := q)
    (hzero := hzero) (hne := hne1))
  have hEq1 :=
    gHat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := q)
      (hzero := hzero) (hne := hne1) (rep := rep) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hEq2 :=
    gHat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := q)
      (hzero := hzero) (hne := hne2) (rep := rep) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  calc
    gHat f cand q hzero hne1 = gRat f cand q rep := hEq1
    _ = gHat f cand q hzero hne2 := by simpa using hEq2.symm

lemma winnerRegionHatC_eq_of_hne (f : Rule ℕ C) (k : ℕ) (cand W : Finset C)
    (hne1 hne2 : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    winnerRegionHatC f cand W hne1 = winnerRegionHatC f cand W hne2 := by
  ext v
  constructor
  · rintro ⟨hzero, hW⟩
    have hEq :=
      gHat_eq_of_hne' (f := f) (cand := cand) (k := k) (q := v) (hzero := hzero)
        (hne1 := hne1) (hne2 := hne2) (hanon := hanon) (hcons := hcons)
        (hneu := hneu) (hbc := hbc) (hwf := hwf)
    exact ⟨hzero, by simpa [hEq] using hW⟩
  · rintro ⟨hzero, hW⟩
    have hEq :=
      gHat_eq_of_hne' (f := f) (cand := cand) (k := k) (q := v) (hzero := hzero)
        (hne1 := hne2) (hne2 := hne1) (hanon := hanon) (hcons := hcons)
        (hneu := hneu) (hbc := hbc) (hwf := hwf)
    exact ⟨hzero, by simpa [hEq] using hW⟩

lemma winnerRegionRealHatC_eq_of_hne (f : Rule ℕ C) (k : ℕ) (cand W : Finset C)
    (hne1 hne2 : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    winnerRegionRealHatC f cand W hne1 = winnerRegionRealHatC f cand W hne2 := by
  have hhat :
      winnerRegionHatC f cand W hne1 = winnerRegionHatC f cand W hne2 :=
    winnerRegionHatC_eq_of_hne (f := f) (k := k) (cand := cand) (W := W)
      (hne1 := hne1) (hne2 := hne2) (hanon := hanon) (hcons := hcons) (hneu := hneu)
      (hbc := hbc) (hwf := hwf)
  simpa [winnerRegionRealHatC, hhat]

lemma winnerRegionRealHatC_congr_cand (f : Rule ℕ C) (k : ℕ) (cand1 cand2 W : Finset C)
    (hCand : cand1 = cand2) (hne1 : (ballotSpaceC cand1).Nonempty)
    (hne2 : (ballotSpaceC cand2).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand1) (hwf : Rule.WellFormed f k) :
    winnerRegionRealHatC f cand1 W hne1 = winnerRegionRealHatC f cand2 W hne2 := by
  cases hCand
  exact
    winnerRegionRealHatC_eq_of_hne (f := f) (k := k) (cand := cand1) (W := W)
      (hne1 := hne1) (hne2 := hne2) (hanon := hanon) (hcons := hcons) (hneu := hneu)
      (hbc := hbc) (hwf := hwf)

lemma winnerRegionHatC_perm_iff (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (τ : Equiv.Perm C)
    (hwf : Rule.WellFormed f k) (v : Vector C) :
    v ∈ winnerRegionHatC f cand W hne ↔
      permuteVector τ v ∈
        winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
          (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  constructor
  · intro hv
    exact winnerRegionHatC_neutral (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (τ := τ)
      (hwf := hwf) (v := v) hv
  · intro hv
    have hne' := ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne
    have hne'' : (ballotSpaceC cand).Nonempty := by
      simpa [Finset.image_image, Function.comp] using
        (ballotSpaceC_nonempty_image (cand := cand.image τ) (τ := τ.symm) hne')
    have hv' :=
      winnerRegionHatC_neutral (f := f) (k := k) (cand := cand.image τ)
        (W := permuteCommittee τ W) (hne := hne') (hanon := hanon) (hcons := hcons)
        (hneu := hneu) (hbc := Rule.BallotCountInvariant.image (f := f)
          (cand := cand) (τ := τ) hbc hneu) (τ := τ.symm) (hwf := hwf)
        (v := permuteVector τ v) hv
    rcases hv' with ⟨hzero', hW'⟩
    have hzeroCand : IsBallotVector cand v := by
      simpa [permuteVector_symm, Finset.image_image, Function.comp] using hzero'
    have hW'' : W ∈ gHat f cand v hzeroCand hne'' := by
      simpa [permuteVector_symm, Finset.image_image, Function.comp, permuteCommittee] using hW'
    have hEq :=
      gHat_eq_of_hne' (f := f) (cand := cand) (k := k) (q := v) (hzero := hzeroCand)
        (hne1 := hne'') (hne2 := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu)
        (hbc := hbc) (hwf := hwf)
    refine ⟨hzeroCand, ?_⟩
    simpa [hEq] using hW''

lemma winnerRegionHatC_image (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (τ : Equiv.Perm C)
    (hwf : Rule.WellFormed f k) :
    permuteVector τ '' winnerRegionHatC f cand W hne =
      winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
        (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  ext v
  constructor
  · rintro ⟨v0, hv0, rfl⟩
    exact (winnerRegionHatC_perm_iff (f := f) (k := k) (cand := cand) (W := W)
      (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
      (τ := τ) (hwf := hwf) (v := v0)).1 hv0
  · intro hv
    have hne' := ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne
    have hbc' : Rule.BallotCountInvariant f (cand.image τ) :=
      Rule.BallotCountInvariant.image (f := f) (cand := cand) (τ := τ) hbc hneu
    have hv' :=
      (winnerRegionHatC_perm_iff (f := f) (k := k) (cand := cand.image τ)
        (W := permuteCommittee τ W) (hne := hne') (hanon := hanon) (hcons := hcons)
        (hneu := hneu) (hbc := hbc') (τ := τ.symm) (hwf := hwf) (v := v)).1 hv
    refine ⟨permuteVector τ.symm v, ?_, ?_⟩
    · have hne'' : (ballotSpaceC cand).Nonempty := by
        simpa [Finset.image_image, Function.comp] using
          ballotSpaceC_nonempty_image (cand := cand.image τ) (τ := τ.symm) hne'
      rcases hv' with ⟨hzero, hW⟩
      have hzero' : IsBallotVector cand (permuteVector τ.symm v) := by
        simpa [Finset.image_image, Function.comp] using hzero
      have hEq :=
        gHat_eq_of_hne' (f := f) (cand := cand) (k := k) (q := permuteVector τ.symm v)
          (hzero := hzero') (hne1 := hne'') (hne2 := hne) (hanon := hanon) (hcons := hcons)
          (hneu := hneu) (hbc := hbc) (hwf := hwf)
      have hW0 : W ∈ gHat f cand (permuteVector τ.symm v) hzero' hne'' := by
        simpa [Finset.image_image, Function.comp, permuteCommittee] using hW
      have hW' : W ∈ gHat f cand (permuteVector τ.symm v) hzero' hne := by
        simpa [hEq] using hW0
      exact ⟨hzero', hW'⟩
    · simpa using (permuteVector_symm (τ := τ.symm) (v := v))

lemma winnerRegionHatC_toReal_image (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (τ : Equiv.Perm C)
    (hwf : Rule.WellFormed f k) :
    permuteVectorR τ '' (toRealVector '' winnerRegionHatC f cand W hne) =
      toRealVector '' winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
        (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  ext x
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨permuteVector τ v, ?_, ?_⟩
    · exact (winnerRegionHatC_perm_iff (f := f) (k := k) (cand := cand) (W := W)
        (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
        (τ := τ) (hwf := hwf) (v := v)).1 hv
    · simp [permuteVectorR_toRealVector]
  · rintro ⟨v, hv, rfl⟩
    have hne' := ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne
    have hbc' : Rule.BallotCountInvariant f (cand.image τ) :=
      Rule.BallotCountInvariant.image (f := f) (cand := cand) (τ := τ) hbc hneu
    have hv' :=
      (winnerRegionHatC_perm_iff (f := f) (k := k) (cand := cand.image τ)
        (W := permuteCommittee τ W) (hne := hne') (hanon := hanon) (hcons := hcons)
        (hneu := hneu) (hbc := hbc') (τ := τ.symm) (hwf := hwf) (v := v)).1 hv
    have hne'' : (ballotSpaceC cand).Nonempty := by
      simpa [Finset.image_image, Function.comp] using
        ballotSpaceC_nonempty_image (cand := cand.image τ) (τ := τ.symm) hne'
    rcases hv' with ⟨hzero, hW⟩
    have hzero' : IsBallotVector cand (permuteVector τ.symm v) := by
      simpa [Finset.image_image, Function.comp] using hzero
    have hEq :=
      gHat_eq_of_hne' (f := f) (cand := cand) (k := k) (q := permuteVector τ.symm v)
        (hzero := hzero') (hne1 := hne'') (hne2 := hne) (hanon := hanon) (hcons := hcons)
        (hneu := hneu) (hbc := hbc) (hwf := hwf)
    have hW0 : W ∈ gHat f cand (permuteVector τ.symm v) hzero' hne'' := by
      simpa [Finset.image_image, Function.comp, permuteCommittee] using hW
    have hW' : W ∈ gHat f cand (permuteVector τ.symm v) hzero' hne := by
      simpa [hEq] using hW0
    refine ⟨toRealVector (permuteVector τ.symm v), ?_, ?_⟩
    · exact ⟨permuteVector τ.symm v, ⟨hzero', hW'⟩, rfl⟩
    · have h := congrArg toRealVector (permuteVector_symm (τ := τ.symm) (v := v))
      simpa [permuteVectorR_toRealVector] using h

lemma winnerRegionRealHatC_image (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (τ : Equiv.Perm C)
    (hwf : Rule.WellFormed f k) :
    permuteVectorR τ '' winnerRegionRealHatC f cand W hne =
      winnerRegionRealHatC f (cand.image τ) (permuteCommittee τ W)
        (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  classical
  calc
    permuteVectorR τ '' winnerRegionRealHatC f cand W hne =
        permuteVectorR τ '' closure
          (toRealVector '' winnerRegionHatC f cand W hne) := by
          rfl
    _ = closure (permuteVectorR τ '' (toRealVector '' winnerRegionHatC f cand W hne)) := by
          simpa [permuteVectorR_homeomorph_apply] using
            (Homeomorph.image_closure (permuteVectorR_homeomorph (C := C) τ)
              (toRealVector '' winnerRegionHatC f cand W hne))
    _ = closure
          (toRealVector '' winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
            (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne)) := by
          simpa [winnerRegionHatC_toReal_image (f := f) (k := k) (cand := cand) (W := W)
            (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
            (τ := τ) (hwf := hwf)]
    _ = winnerRegionRealHatC f (cand.image τ) (permuteCommittee τ W)
          (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
          rfl

lemma winnerRegionRealHatC_neutral (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (τ : Equiv.Perm C)
    (hwf : Rule.WellFormed f k) (v : VectorR C) :
    v ∈ winnerRegionRealHatC f cand W hne →
      permuteVectorR τ v ∈
        winnerRegionRealHatC f (cand.image τ) (permuteCommittee τ W)
          (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  intro hv
  have hmem :
      permuteVectorR τ v ∈ permuteVectorR τ '' winnerRegionRealHatC f cand W hne :=
    ⟨v, hv, rfl⟩
  simpa [winnerRegionRealHatC_image (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
    (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (τ := τ) (hwf := hwf)]
    using hmem

lemma winnerRegionRealHatC_neutral_fix (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (τ : Equiv.Perm C)
    (hCand : cand.image τ = cand) (hwf : Rule.WellFormed f k) (v : VectorR C) :
    v ∈ winnerRegionRealHatC f cand W hne →
      permuteVectorR τ v ∈ winnerRegionRealHatC f cand (permuteCommittee τ W) hne := by
  intro hv
  have hv' :=
    winnerRegionRealHatC_neutral (f := f) (k := k) (cand := cand) (W := W)
      (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
      (τ := τ) (hwf := hwf) (v := v) hv
  have hne' : (ballotSpaceC (cand.image τ)).Nonempty :=
    ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne
  have hbc' : Rule.BallotCountInvariant f (cand.image τ) :=
    Rule.BallotCountInvariant.image (f := f) (cand := cand) (τ := τ) hbc hneu
  have hEq :=
    winnerRegionRealHatC_congr_cand (f := f) (k := k) (cand1 := cand.image τ)
      (cand2 := cand) (W := permuteCommittee τ W) (hCand := hCand) (hne1 := hne')
      (hne2 := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc')
      (hwf := hwf)
  simpa [hEq] using hv'


lemma winnerRegionHatC_profile_iff (f : Rule ℕ C) (k : ℕ) (P : Profile ℕ C) (W : Finset C)
    (hbc : Rule.BallotCountInvariant f P.candidates) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f) (hwf : Rule.WellFormed f k) :
    profileVectorRat P ∈
        winnerRegionHatC f P.candidates W (ballotSpaceC_nonempty_of_profile P) ↔
      W ∈ f P := by
  classical
  constructor
  · rintro ⟨hzero, hW⟩
    let rep := Classical.choice
      (RatRep.exists_of_support (cand := P.candidates) (q := profileVectorRat P)
        (hzero := hzero) (hne := ballotSpaceC_nonempty_of_profile P))
    have hEq1 :=
      gHat_eq_of_rep_full (f := f) (cand := P.candidates) (k := k)
        (q := profileVectorRat P) (hzero := hzero)
        (hne := ballotSpaceC_nonempty_of_profile P) (rep := rep) (hanon := hanon)
        (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
    have hEq2 :=
      gHat_eq_of_rep_full (f := f) (cand := P.candidates) (k := k)
        (q := profileVectorRat P) (hzero := profileVectorRat_ballotSpace_zero P)
        (hne := ballotSpaceC_nonempty_of_profile P) (rep := rep) (hanon := hanon)
        (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
    have hEq :
        gHat f P.candidates (profileVectorRat P) hzero (ballotSpaceC_nonempty_of_profile P) =
          gHat f P.candidates (profileVectorRat P) (profileVectorRat_ballotSpace_zero P)
            (ballotSpaceC_nonempty_of_profile P) := by
      calc
        gHat f P.candidates (profileVectorRat P) hzero (ballotSpaceC_nonempty_of_profile P)
            = gRat f P.candidates (profileVectorRat P) rep := hEq1
        _ = gHat f P.candidates (profileVectorRat P) (profileVectorRat_ballotSpace_zero P)
            (ballotSpaceC_nonempty_of_profile P) := by
              simpa using hEq2.symm
    have hEqP :=
      gHat_profileVectorRat (f := f) (k := k) (P := P) (hbc := hbc) (hanon := hanon)
        (hcons := hcons) (hneu := hneu) (hwf := hwf)
    simpa [hEq, hEqP] using hW
  · intro hW
    exact mem_winnerRegionHatC (f := f) (k := k) (P := P) (W := W) hW
      (hbc := hbc) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hwf := hwf)

lemma winnerRegionHatC_toReal_mem (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (v : Vector C)
    (hv : v ∈ winnerRegionHatC f cand W hne) :
    toRealVector v ∈ winnerRegionRealHatC f cand W hne := by
  exact subset_closure ⟨v, hv, rfl⟩

lemma winnerRegionHatC_scaled_sum_nat (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand)
    (hwf : Rule.WellFormed f k) (v1 v2 : Vector C) (n m : ℕ) :
    v1 ∈ winnerRegionHatC f cand W hne →
      v2 ∈ winnerRegionHatC f cand W hne →
        scaleVectorQ (n + 1) v1 + scaleVectorQ (m + 1) v2 ∈ winnerRegionHatC f cand W hne := by
  intro hv1 hv2
  have hv1' := winnerRegionHatC_natScale (f := f) (k := k) (cand := cand) (W := W)
    (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
    (hwf := hwf) (v := v1) hv1 n
  have hv2' := winnerRegionHatC_natScale (f := f) (k := k) (cand := cand) (W := W)
    (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
    (hwf := hwf) (v := v2) hv2 m
  exact winnerRegionHatC_add (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
    (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
    (v1 := scaleVectorQ (n + 1) v1) (v2 := scaleVectorQ (m + 1) v2) hv1' hv2'

lemma winnerRegionHatC_nonempty_of_nonimposing (f : Rule ℕ C) (k : ℕ)
    (cand W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (hnon : Rule.NonImposing f cand k) (hWsub : W ⊆ cand) (hWcard : W.card = k)
    (hbc : Rule.BallotCountInvariant f cand) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f) (hwf : Rule.WellFormed f k) :
    (winnerRegionHatC f cand W hne).Nonempty := by
  classical
  obtain ⟨P, hPcand, hP⟩ := hnon W hWsub hWcard
  have hW : W ∈ f P := by
    simpa [hP] using (Finset.mem_singleton_self W)
  have hzeroCand : IsBallotVector cand (profileVectorRat P) := by
    simpa [hPcand] using profileVectorRat_ballotSpace_zero P
  have hne' : (ballotSpaceC P.candidates).Nonempty := by
    simpa [hPcand] using hne
  have hEq :
      gHat f cand (profileVectorRat P) hzeroCand hne =
        gHat f P.candidates (profileVectorRat P) (profileVectorRat_ballotSpace_zero P)
          (ballotSpaceC_nonempty_of_profile P) := by
    simpa [hPcand] using
      (gHat_eq_of_hne (f := f) (cand := P.candidates) (k := k)
        (q := profileVectorRat P) (hzero := profileVectorRat_ballotSpace_zero P)
        (hne1 := ballotSpaceC_nonempty_of_profile P) (hne2 := hne')
        (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)).symm
  refine ⟨profileVectorRat P, ?_⟩
  refine ⟨hzeroCand, ?_⟩
  have hbcP : Rule.BallotCountInvariant f P.candidates := by
    simpa [hPcand] using hbc
  have hEqP :=
    gHat_profileVectorRat (f := f) (k := k) (P := P) (hbc := hbcP) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hwf := hwf)
  have hW' : W ∈ gHat f P.candidates (profileVectorRat P)
      (profileVectorRat_ballotSpace_zero P) (ballotSpaceC_nonempty_of_profile P) := by
    simpa [hEqP] using hW
  simpa [hEq] using hW'

lemma winnerRegionRealHatC_nonempty_of_nonimposing (f : Rule ℕ C) (k : ℕ)
    (cand W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (hnon : Rule.NonImposing f cand k) (hWsub : W ⊆ cand) (hWcard : W.card = k)
    (hbc : Rule.BallotCountInvariant f cand) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f) (hwf : Rule.WellFormed f k) :
    (winnerRegionRealHatC f cand W hne).Nonempty := by
  rcases winnerRegionHatC_nonempty_of_nonimposing (f := f) (k := k) (cand := cand) (W := W)
      (hne := hne) (hnon := hnon) (hWsub := hWsub) (hWcard := hWcard) (hbc := hbc)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hwf := hwf) with ⟨v, hv⟩
  refine ⟨toRealVector v, ?_⟩
  exact winnerRegionHatC_toReal_mem (f := f) (cand := cand) (W := W) (hne := hne) (v := v) hv

lemma winnerRegionHatC_cover (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (v : Vector C)
    (hzero : IsBallotVector cand v) (hne : (ballotSpaceC cand).Nonempty)
    (hwf : Rule.WellFormed f k) :
    ∃ W ∈ CommitteesC cand k, v ∈ winnerRegionHatC f cand W hne := by
  classical
  rcases gHat_nonempty (f := f) (cand := cand) (q := v) (hzero := hzero) (hne := hne)
      (k := k) hwf with ⟨W, hW⟩
  have hWcomm := gHat_committee (f := f) (cand := cand) (q := v) (hzero := hzero)
    (hne := hne) (k := k) hwf hW
  refine ⟨W, (mem_CommitteesC_iff (cand := cand) (W := W) (k := k)).2 hWcomm, ?_⟩
  exact ⟨hzero, hW⟩

lemma mem_winnerRegionRatC (f : Rule ℕ C) (P : Profile ℕ C) (W : Finset C)
    (hW : W ∈ f P) : profileVectorRat P ∈ winnerRegionRatC f P.candidates W := by
  exact ⟨P, rfl, rfl, hW⟩

lemma winnerRegionRatC_add (f : Rule ℕ C) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (cand : Finset C) (W : Finset C) (v1 v2 : Vector C) :
    v1 ∈ winnerRegionRatC f cand W →
      v2 ∈ winnerRegionRatC f cand W →
        v1 + v2 ∈ winnerRegionRatC f cand W := by
  rintro ⟨P, hPcand, hPv, hWP⟩ ⟨Q, hQcand, hQv, hWQ⟩
  have hcand : P.candidates = Q.candidates := by
    simpa [hPcand, hQcand]
  refine ⟨sumDisjointify P Q hcand, ?_, ?_, ?_⟩
  · simpa [sumDisjointify] using hPcand
  · have hvec := profileVectorRat_sumDisjointify (P := P) (Q := Q) (hcand := hcand)
    simpa [hPv, hQv] using hvec
  · exact winner_sumDisjointify (f := f) hanon hcons P Q hcand W hWP hWQ

lemma winnerRegionRatC_natScale (f : Rule ℕ C) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (cand : Finset C) (W : Finset C) (v : Vector C) :
    v ∈ winnerRegionRatC f cand W →
      ∀ n, ((n + 1 : ℕ) : ℚ) • v ∈ winnerRegionRatC f cand W := by
  intro hv n
  rcases hv with ⟨P, hPcand, hPv, hW⟩
  refine ⟨duplicateProfileDisjoint P n, ?_, ?_, ?_⟩
  · simpa [duplicateProfileDisjoint_candidates] using hPcand
  · have hvec := profileVectorRat_duplicateProfileDisjoint (P := P) n
    simpa [hPv] using hvec
  · exact winner_duplicateProfileDisjoint (f := f) hanon hcons P W hW n

lemma winnerRegionRatC_neutral (f : Rule ℕ C) (hneu : Rule.Neutral f)
    (cand : Finset C) (W : Finset C) (v : Vector C) (τ : Equiv.Perm C) :
    v ∈ winnerRegionRatC f cand W →
      permuteVector τ v ∈ winnerRegionRatC f (cand.image τ) (permuteCommittee τ W) := by
  rintro ⟨P, hPcand, hPv, hW⟩
  refine ⟨Profile.permuteCandidates τ P, ?_, ?_, ?_⟩
  · simpa [Profile.permuteCandidates, hPcand]
  · have hvec := permuteVector_profileVectorRat (τ := τ) (P := P)
    simpa [hPv, permuteVector] using hvec
  · have hmem : permuteCommittee τ W ∈ f (Profile.permuteCandidates τ P) := by
      have hmem' : permuteCommittee τ W ∈ Profile.permuteCommittees τ (f P) :=
        Finset.mem_image_of_mem _ hW
      simpa [hneu P τ] using hmem'
    exact hmem

lemma winnerRegionRatC_scaled_sum_nat (f : Rule ℕ C) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (cand : Finset C) (W : Finset C)
    (v1 v2 : Vector C) (n m : ℕ) :
    v1 ∈ winnerRegionRatC f cand W →
      v2 ∈ winnerRegionRatC f cand W →
        ((n + 1 : ℕ) : ℚ) • v1 + ((m + 1 : ℕ) : ℚ) • v2 ∈ winnerRegionRatC f cand W := by
  intro hv1 hv2
  have hv1' := winnerRegionRatC_natScale (f := f) (hanon := hanon) (hcons := hcons)
    (cand := cand) (W := W) (v := v1) hv1 n
  have hv2' := winnerRegionRatC_natScale (f := f) (hanon := hanon) (hcons := hcons)
    (cand := cand) (W := W) (v := v2) hv2 m
  exact winnerRegionRatC_add (f := f) (hanon := hanon) (hcons := hcons)
    (cand := cand) (W := W) (v1 := ((n + 1 : ℕ) : ℚ) • v1) (v2 := ((m + 1 : ℕ) : ℚ) • v2)
    hv1' hv2'

-- ============================================================================
-- Hyperplane argument in the ballot-space submodule
-- ============================================================================

noncomputable def ballotSubmodule (cand : Finset C) : Submodule ℝ (VectorR C) where
  carrier := {v | IsBallotVector cand v}
  zero_mem' := by
    intro A hA
    simp
  add_mem' := by
    intro v w hv hw A hA
    simp [hv A hA, hw A hA]
  smul_mem' := by
    intro r v hv A hA
    simp [hv A hA]

lemma ballotSubmodule_closed (cand : Finset C) :
    IsClosed ((ballotSubmodule cand : Submodule ℝ (VectorR C)) : Set (VectorR C)) := by
  classical
  change IsClosed {v : VectorR C | IsBallotVector cand v}
  have hset :
      {v : VectorR C | IsBallotVector cand v} =
        ⋂ A : Finset C, {v : VectorR C | A ∉ ballotSpaceC cand → v A = 0} := by
    ext v
    simp [IsBallotVector]
  refine hset ▸ ?_
  refine isClosed_iInter ?_
  intro A
  by_cases hA : A ∈ ballotSpaceC cand
  · simp [hA]
  · have hclosed : IsClosed {v : VectorR C | v A = 0} := by
      simpa using (isClosed_eq (continuous_apply A) (continuous_const))
    simpa [hA] using hclosed

instance ballotSubmodule_completeSpace (cand : Finset C) :
    CompleteSpace (ballotSubmodule cand) := by
  classical
  have hclosed :
      IsClosed ((ballotSubmodule cand : Submodule ℝ (VectorR C)) : Set (VectorR C)) :=
    ballotSubmodule_closed (cand := cand)
  simpa using hclosed.completeSpace_coe

abbrev BallotIndex (cand : Finset C) := {A : Finset C // A ∈ ballotSpaceC cand}

noncomputable instance ballotIndexFintype (cand : Finset C) : Fintype (BallotIndex cand) :=
  Fintype.ofFinset (ballotSpaceC cand) (by intro A; rfl)

def restrictBallotVec (cand : Finset C) (v : Vector C) : BallotIndex cand → ℚ :=
  fun A => v A.1

def restrictBallotVecR (cand : Finset C) (v : VectorR C) : BallotIndex cand → ℝ :=
  fun A => v A.1

noncomputable def restrictBallotVecR_linear (cand : Finset C) :
    VectorR C →ₗ[ℝ] (BallotIndex cand → ℝ) where
  toFun := restrictBallotVecR cand
  map_add' := by
    intro v w
    rfl
  map_smul' := by
    intro r v
    rfl

lemma mem_convexHull_winnerRegionHatC_of_mem_convexHull_toReal (f : Rule ℕ C) (cand : Finset C)
    (W : Finset C) (hne : (ballotSpaceC cand).Nonempty) (v : Vector C)
    (hreal : toRealVector v ∈ convexHull ℝ
      (toRealVector '' winnerRegionHatC f cand W hne)) :
    v ∈ convexHull ℚ (winnerRegionHatC f cand W hne) := by
  classical
  rcases
      (mem_convexHull_iff_exists_fintype (R := ℝ)
        (s := toRealVector '' winnerRegionHatC f cand W hne)
        (x := toRealVector v)).1 hreal with
    ⟨ι, _inst, wR, zR, hw0, hw1, hz, hsum⟩
  have hz' :
      ∀ i, ∃ q, q ∈ winnerRegionHatC f cand W hne ∧ toRealVector q = zR i := by
    intro i
    rcases hz i with ⟨q, hq, hqeq⟩
    exact ⟨q, hq, hqeq⟩
  choose q hqmem hqeq using hz'
  have hqzero : ∀ i, IsBallotVector cand (q i) := by
    intro i
    rcases hqmem i with ⟨hqzero, _⟩
    exact hqzero
  let I := Unit ⊕ BallotIndex cand
  let A_mat : Matrix I ι ℚ := fun i j =>
    match i with
    | Sum.inl _ => 1
    | Sum.inr a => restrictBallotVec cand (q j) a
  let b_vec : I → ℚ := fun i =>
    match i with
    | Sum.inl _ => 1
    | Sum.inr a => restrictBallotVec cand v a
  have hAxR : (A_mat.map (Rat.castHom ℝ)) *ᵥ wR = fun i => (b_vec i : ℝ) := by
    funext i
    cases i with
    | inl _ =>
        have hw1' : (∑ j, wR j) = 1 := hw1
        simpa [A_mat, b_vec, Matrix.mulVec, dotProduct, hw1', mul_comm, mul_left_comm, mul_assoc]
    | inr a =>
        have hsum_a := congrArg (fun f => f a.1) hsum
        have hzRew : ∀ i, zR i = toRealVector (q i) := by
          intro i
          simpa using (hqeq i).symm
        have hsum_a' :
            (∑ j, wR j * (q j a.1 : ℝ)) = (v a.1 : ℝ) := by
          simpa [hzRew, toRealVector, Pi.smul_apply, smul_eq_mul] using hsum_a
        have hsum_a'' :
            (∑ j, (q j a.1 : ℝ) * wR j) = (v a.1 : ℝ) := by
          simpa [mul_comm] using hsum_a'
        simpa [A_mat, b_vec, Matrix.mulVec, dotProduct, restrictBallotVec, hsum_a'']
  rcases exists_rat_nonneg_solution_of_real A_mat b_vec ⟨wR, hw0, hAxR⟩ with
    ⟨wQ, hwQ0, hAxQ⟩
  have hwQ1 : ∑ j, wQ j = 1 := by
    have hAxQ' := congrArg (fun f => f (Sum.inl ())) hAxQ
    simpa [A_mat, b_vec, Matrix.mulVec, dotProduct] using hAxQ'
  have hvballot : IsBallotVector cand v := by
    intro A hA
    have hsumA := congrArg (fun f => f A) hsum
    have hzA : ∀ i, zR i A = 0 := by
      intro i
      have hqzeroA := hqzero i A hA
      have : toRealVector (q i) A = 0 := by
        simpa [toRealVector, hqzeroA]
      simpa [hqeq i] using this
    have hsumA' : (v A : ℝ) = 0 := by
      simpa [hzA, toRealVector, Pi.smul_apply, smul_eq_mul] using hsumA.symm
    exact_mod_cast hsumA'
  have hx : ∑ j, wQ j • q j = v := by
    ext A
    by_cases hA : A ∈ ballotSpaceC cand
    · have hAxQ' := congrArg (fun f => f (Sum.inr ⟨A, hA⟩)) hAxQ
      have hAxQ'' : (∑ j, wQ j * q j A) = v A := by
        simpa [A_mat, b_vec, Matrix.mulVec, dotProduct, restrictBallotVec, mul_comm] using hAxQ'
      simpa [smul_eq_mul] using hAxQ''
    · have hqzeroA : ∀ i, q i A = 0 := by
        intro i
        exact hqzero i A hA
      have hvA : v A = 0 := hvballot A hA
      simp [hqzeroA, hvA]
  refine mem_convexHull_of_exists_fintype
    (R := ℚ) (s := winnerRegionHatC f cand W hne) (x := v) (ι := ι)
    (w := wQ) (z := q) ?_ ?_ ?_ ?_
  · exact hwQ0
  · exact hwQ1
  · intro i
    exact hqmem i
  · exact hx

lemma mem_winnerRegionHatC_of_mem_convexHull_toReal (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (W : Finset C) (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) (v : Vector C)
    (hreal : toRealVector v ∈ convexHull ℝ
      (toRealVector '' winnerRegionHatC f cand W hne)) :
    v ∈ winnerRegionHatC f cand W hne := by
  have hv' :=
    mem_convexHull_winnerRegionHatC_of_mem_convexHull_toReal (f := f) (cand := cand) (W := W)
      (hne := hne) (v := v) hreal
  have hconv :=
    winnerRegionHatC_convexHull_eq (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
  simpa [hconv] using hv'

noncomputable def ballotSubmodule_restrict (cand : Finset C) :
    ballotSubmodule cand →ₗ[ℝ] (BallotIndex cand → ℝ) where
  toFun v A := (v : VectorR C) A.1
  map_add' := by
    intro v w
    rfl
  map_smul' := by
    intro r v
    rfl

lemma IsBallotVector.toRealVector (cand : Finset C) {v : Vector C}
    (hv : IsBallotVector cand v) : IsBallotVector cand (toRealVector v) := by
  intro A hA
  have hv0 : v A = 0 := hv A hA
  change (v A : ℝ) = 0
  exact_mod_cast hv0

lemma ballotSubmodule_restrict_toRealVec (cand : Finset C) (v : Vector C)
    (hv : IsBallotVector cand v) :
    ballotSubmodule_restrict cand ⟨toRealVector v, IsBallotVector.toRealVector cand hv⟩ =
      toRealVec (restrictBallotVec cand v) := by
  rfl

lemma restrictBallotVecR_linear_toRealVec (cand : Finset C) (v : Vector C) :
    restrictBallotVecR_linear cand (toRealVector v) =
      toRealVec (restrictBallotVec cand v) := by
  rfl

noncomputable def ballotSubmodule_extend (cand : Finset C) :
    (BallotIndex cand → ℝ) →ₗ[ℝ] ballotSubmodule cand where
  toFun f :=
    ⟨fun A => if hA : A ∈ ballotSpaceC cand then f ⟨A, hA⟩ else 0, by
      intro A hA
      simp [hA]⟩
  map_add' := by
    intro f g
    ext A
    by_cases hA : A ∈ ballotSpaceC cand <;> simp [hA]
  map_smul' := by
    intro r f
    ext A
    by_cases hA : A ∈ ballotSpaceC cand <;> simp [hA]

lemma ballotSubmodule_restrict_extend (cand : Finset C) (f : BallotIndex cand → ℝ) :
    ballotSubmodule_restrict cand (ballotSubmodule_extend cand f) = f := by
  funext A
  simp [ballotSubmodule_restrict, ballotSubmodule_extend, A.property]

lemma ballotSubmodule_extend_restrict (cand : Finset C) (v : ballotSubmodule cand) :
    ballotSubmodule_extend cand (ballotSubmodule_restrict cand v) = v := by
  ext A
  by_cases hA : A ∈ ballotSpaceC cand
  · simp [ballotSubmodule_restrict, ballotSubmodule_extend, hA]
  · have hv0 : (v : VectorR C) A = 0 := v.property A hA
    simp [ballotSubmodule_restrict, ballotSubmodule_extend, hA, hv0]

noncomputable def ballotSubmodule_equiv (cand : Finset C) :
    ballotSubmodule cand ≃ₗ[ℝ] (BallotIndex cand → ℝ) where
  toLinearMap := ballotSubmodule_restrict cand
  invFun := ballotSubmodule_extend cand
  left_inv := ballotSubmodule_extend_restrict cand
  right_inv := ballotSubmodule_restrict_extend cand

instance ballotSubmodule_finiteDimensional (cand : Finset C) :
    FiniteDimensional ℝ (ballotSubmodule cand) := by
  classical
  exact
    FiniteDimensional.of_injective (ballotSubmodule_equiv cand).toLinearMap
      (ballotSubmodule_equiv cand).injective

noncomputable def ballotSubmodule_homeomorph (cand : Finset C) :
    ballotSubmodule cand ≃ₜ (BallotIndex cand → ℝ) where
  toEquiv := ballotSubmodule_equiv cand
  continuous_toFun := by
    refine continuous_pi ?_
    intro A
    simpa [ballotSubmodule_restrict] using
      (continuous_apply A.1).comp continuous_subtype_val
  continuous_invFun := by
    have hcont :
        Continuous fun f : BallotIndex cand → ℝ =>
          (ballotSubmodule_extend cand f : VectorR C) := by
      refine continuous_pi ?_
      intro A
      by_cases hA : A ∈ ballotSpaceC cand
      · simpa [ballotSubmodule_extend, hA] using
          (continuous_apply (⟨A, hA⟩ : BallotIndex cand))
      · simpa [ballotSubmodule_extend, hA] using
          (continuous_const : Continuous fun _ : BallotIndex cand → ℝ => (0 : ℝ))
    exact hcont.subtype_mk (fun f => (ballotSubmodule_extend cand f).property)

lemma baireSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [BaireSpace X] (h : X ≃ₜ Y) : BaireSpace Y := by
  classical
  refine ⟨?_⟩
  intro f hfopen hfdense
  let g : ℕ → Set X := fun n => h ⁻¹' f n
  have hopen : ∀ n, IsOpen (g n) := by
    intro n
    simpa [g] using (hfopen n).preimage h.continuous
  have hdense : ∀ n, Dense (g n) := by
    intro n
    have hOQ : IsOpenQuotientMap h := Homeomorph.isOpenQuotientMap h
    have hdn : Dense (f n) := hfdense n
    simpa [g] using (IsOpenQuotientMap.dense_preimage_iff (f := h) hOQ).2 hdn
  have hdense_inter : Dense (⋂ n, g n) :=
    BaireSpace.baire_property g hopen hdense
  have hpre : h ⁻¹' (⋂ n, f n) = ⋂ n, g n := by
    ext x
    simp [g]
  have hOQ : IsOpenQuotientMap h := Homeomorph.isOpenQuotientMap h
  have : Dense (h ⁻¹' (⋂ n, f n)) := by
    simpa [hpre] using hdense_inter
  exact (IsOpenQuotientMap.dense_preimage_iff (f := h) hOQ).1 this

instance ballotSubmodule_baireSpace (cand : Finset C) :
    BaireSpace (ballotSubmodule cand) := by
  classical
  haveI : BaireSpace (BallotIndex cand → ℝ) := by infer_instance
  exact baireSpace_of_homeomorph (ballotSubmodule_homeomorph cand).symm

lemma IsBallotVector.permuteR (cand : Finset C) (τ : Equiv.Perm C) (v : VectorR C)
    (hzero : IsBallotVector cand v) :
    IsBallotVector (cand.image τ) (permuteVectorR τ v) := by
  intro A hA
  have hA' : A.image τ.symm ∉ ballotSpaceC cand := by
    intro hA'
    exact hA ((mem_ballotSpaceC_iff_image_perm (cand := cand) (A := A) (τ := τ)).2 hA')
  simpa [permuteVectorR] using hzero (A := A.image τ.symm) hA'

noncomputable def permuteVectorR_sub_homeomorph (cand : Finset C) (τ : Equiv.Perm C)
    (hCand : cand.image τ = cand) :
    ballotSubmodule cand ≃ₜ ballotSubmodule cand := by
  classical
  have hCand' : cand.image τ.symm = cand := by
    have h := congrArg (Finset.image τ.symm) hCand
    simpa [Finset.image_image, Function.comp] using h.symm
  refine
    { toEquiv :=
        { toFun := fun v => ⟨permuteVectorR τ (v : VectorR C), ?_⟩
          , invFun := fun v => ⟨permuteVectorR τ.symm (v : VectorR C), ?_⟩
          , left_inv := ?_
          , right_inv := ?_ }
      , continuous_toFun := ?_
      , continuous_invFun := ?_ }
  · have h := IsBallotVector.permuteR (cand := cand) (τ := τ)
      (v := (v : VectorR C)) v.property
    simpa [hCand] using h
  · have h := IsBallotVector.permuteR (cand := cand) (τ := τ.symm)
      (v := (v : VectorR C)) v.property
    simpa [hCand'] using h
  · intro v
    ext A
    have hsymm := permuteVectorR_symm (τ := τ) (v := (v : VectorR C))
    simpa using congrArg (fun f => f A) hsymm
  · intro v
    ext A
    have hsymm := permuteVectorR_symm (τ := τ.symm) (v := (v : VectorR C))
    simpa using congrArg (fun f => f A) hsymm
  · have hcont :
        Continuous fun v : ballotSubmodule cand => permuteVectorR τ (v : VectorR C) := by
      refine continuous_pi ?_
      intro A
      simpa [permuteVectorR] using
        (continuous_apply (A.image τ.symm)).comp continuous_subtype_val
    exact hcont.subtype_mk (fun v => by
      have h := IsBallotVector.permuteR (cand := cand) (τ := τ)
        (v := (v : VectorR C)) v.property
      simpa [hCand] using h)
  · have hcont :
        Continuous fun v : ballotSubmodule cand => permuteVectorR τ.symm (v : VectorR C) := by
      refine continuous_pi ?_
      intro A
      simpa [permuteVectorR] using
        (continuous_apply (A.image τ)).comp continuous_subtype_val
    exact hcont.subtype_mk (fun v => by
      have h := IsBallotVector.permuteR (cand := cand) (τ := τ.symm)
        (v := (v : VectorR C)) v.property
      simpa [hCand'] using h)

def ratCoord (cand : Finset C) (A : Finset C) : Set ℝ :=
  if A ∈ ballotSpaceC cand then Set.range (fun q : ℚ => (q : ℝ)) else {0}

def realCoord (cand : Finset C) (A : Finset C) : Set ℝ :=
  if A ∈ ballotSpaceC cand then Set.univ else {0}

def ratBallotSet (cand : Finset C) : Set (VectorR C) :=
  Set.pi Set.univ (ratCoord cand)

def realBallotSet (cand : Finset C) : Set (VectorR C) :=
  Set.pi Set.univ (realCoord cand)

lemma mem_realBallotSet_iff (cand : Finset C) {v : VectorR C} :
    v ∈ realBallotSet cand ↔ IsBallotVector cand v := by
  constructor
  · intro hv A hA
    have hvA : v A ∈ realCoord cand A := by
      simpa [realBallotSet] using hv A (by simp)
    simpa [realCoord, hA] using hvA
  · intro hv A hAuniv
    by_cases hA : A ∈ ballotSpaceC cand
    · simp [realCoord, hA]
    · have hvA : v A = 0 := hv A hA
      simpa [realCoord, hA] using hvA

lemma mem_ratBallotSet_isBallot (cand : Finset C) {v : VectorR C}
    (hv : v ∈ ratBallotSet cand) : IsBallotVector cand v := by
  intro A hA
  have hvA : v A ∈ ratCoord cand A := by
    simpa [ratBallotSet] using hv A (by simp)
  simpa [ratCoord, hA] using hvA

lemma closure_ratBallotSet (cand : Finset C) :
    closure (ratBallotSet cand) = realBallotSet cand := by
  have hcoord : ∀ A, closure (ratCoord cand A) = realCoord cand A := by
    intro A
    by_cases hA : A ∈ ballotSpaceC cand
    · have hclosure :
        closure (Set.range (fun q : ℚ => (q : ℝ))) = Set.univ := by
          simpa using Rat.denseRange_cast.closure_range
      simpa [ratCoord, realCoord, hA, hclosure]
    · have hclosed : IsClosed ({0} : Set ℝ) := isClosed_singleton
      simpa [ratCoord, realCoord, hA, hclosed.closure_eq]
  simpa [ratBallotSet, realBallotSet, hcoord] using
    (closure_pi_set (I := (Set.univ : Set (Finset C))) (s := ratCoord cand))

lemma exists_ratVector_of_mem_ratBallotSet (cand : Finset C) {v : VectorR C}
    (hv : v ∈ ratBallotSet cand) :
    ∃ q : Vector C, IsBallotVector cand q ∧ toRealVector q = v := by
  classical
  let q : Vector C := fun A =>
    if hA : A ∈ ballotSpaceC cand then
      Classical.choose (by
        have hvA : v A ∈ ratCoord cand A := by
          simpa [ratBallotSet] using hv A (by simp)
        simpa [ratCoord, hA] using hvA)
    else 0
  have hqzero : IsBallotVector cand q := by
    intro A hA
    simp [q, hA]
  have hqeq : toRealVector q = v := by
    funext A
    by_cases hA : A ∈ ballotSpaceC cand
    · have hvA : v A ∈ ratCoord cand A := by
        simpa [ratBallotSet] using hv A (by simp)
      have hvA' : ∃ r : ℚ, (r : ℝ) = v A := by
        simpa [ratCoord, hA] using hvA
      have hchoose : ((Classical.choose hvA' : ℚ) : ℝ) = v A :=
        Classical.choose_spec hvA'
      simp [q, toRealVector, hA, hchoose]
    · have hvA : v A = 0 := by
        have hvA' : v A ∈ ratCoord cand A := by
          simpa [ratBallotSet] using hv A (by simp)
        simpa [ratCoord, hA] using hvA'
      simp [q, toRealVector, hA, hvA]
  exact ⟨q, hqzero, hqeq⟩

lemma exists_ratBallot_in_open_submodule (cand : Finset C)
    {U : Set (ballotSubmodule cand)} (hopen : IsOpen U) (hne : U.Nonempty) :
    ∃ q : Vector C, ∃ hq : IsBallotVector cand q,
      (⟨toRealVector q, IsBallotVector.toRealVector cand hq⟩ : ballotSubmodule cand) ∈ U := by
  classical
  rcases hne with ⟨x, hxU⟩
  rcases isOpen_induced_iff.mp hopen with ⟨U', hU', hpre⟩
  have hxU' : (x : VectorR C) ∈ U' := by
    have : x ∈ (fun v : ballotSubmodule cand => (v : VectorR C)) ⁻¹' U' := by
      simpa [hpre] using hxU
    simpa using this
  have hxclosure : (x : VectorR C) ∈ closure (ratBallotSet cand) := by
    have hxreal : (x : VectorR C) ∈ realBallotSet cand := by
      exact (mem_realBallotSet_iff (cand := cand)).2 x.property
    simpa [closure_ratBallotSet (cand := cand)] using hxreal
  have hU'nhds : U' ∈ nhds (x : VectorR C) := IsOpen.mem_nhds hU' hxU'
  rcases (mem_closure_iff_nhds.mp hxclosure) U' hU'nhds with ⟨y, hyU', hyrat⟩
  have hyballot : IsBallotVector cand y := mem_ratBallotSet_isBallot (cand := cand) hyrat
  have hyU : (⟨y, hyballot⟩ : ballotSubmodule cand) ∈ U := by
    have : (⟨y, hyballot⟩ : ballotSubmodule cand) ∈
        (fun v : ballotSubmodule cand => (v : VectorR C)) ⁻¹' U' := by
      simpa using hyU'
    simpa [hpre] using this
  rcases exists_ratVector_of_mem_ratBallotSet (cand := cand) (v := y) hyrat with
    ⟨q, hqzero, hqeq⟩
  refine ⟨q, hqzero, ?_⟩
  have hsub :
      (⟨toRealVector q, IsBallotVector.toRealVector cand hqzero⟩ : ballotSubmodule cand) =
        ⟨y, hyballot⟩ := by
    apply Subtype.ext
    simpa [hqeq]
  simpa [hsub] using hyU


def winnerRegionRealHatC_sub (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) : Set (ballotSubmodule cand) :=
  {v | (v : VectorR C) ∈ winnerRegionRealHatC f cand W hne}

lemma winnerRegionRealHatC_sub_eq_closure (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) :
    winnerRegionRealHatC_sub f cand W hne =
      closure {v : ballotSubmodule cand |
        (v : VectorR C) ∈ toRealVector '' winnerRegionHatC f cand W hne} := by
  classical
  set S : Set (ballotSubmodule cand) :=
    {v | (v : VectorR C) ∈ toRealVector '' winnerRegionHatC f cand W hne}
  have himage :
      ((fun v : ballotSubmodule cand => (v : VectorR C)) '' S) =
        toRealVector '' winnerRegionHatC f cand W hne := by
    ext v
    constructor
    · rintro ⟨v', hv', rfl⟩
      exact hv'
    · rintro ⟨q, hq, rfl⟩
      rcases hq with ⟨hqzero, hqW⟩
      refine ⟨⟨toRealVector q, IsBallotVector.toRealVector cand hqzero⟩, ?_, rfl⟩
      exact ⟨q, ⟨hqzero, hqW⟩, rfl⟩
  ext v
  constructor
  · intro hv
    have hv' :
        (v : VectorR C) ∈
          closure ((fun v : ballotSubmodule cand => (v : VectorR C)) '' S) := by
      simpa [winnerRegionRealHatC_sub, winnerRegionRealHatC, himage] using hv
    exact (closure_subtype (x := v) (s := S)).2 hv'
  · intro hv
    have hv' :
        (v : VectorR C) ∈
          closure ((fun v : ballotSubmodule cand => (v : VectorR C)) '' S) :=
      (closure_subtype (x := v) (s := S)).1 hv
    simpa [winnerRegionRealHatC_sub, winnerRegionRealHatC, himage] using hv'

lemma interior_winnerRegionRealHatC_sub_subset_convexHull (f : Rule ℕ C) (cand : Finset C)
    (W : Finset C) (hne : (ballotSpaceC cand).Nonempty) :
    interior (winnerRegionRealHatC_sub f cand W hne) ⊆
      {v : ballotSubmodule cand |
        (v : VectorR C) ∈ convexHull ℝ (toRealVector '' winnerRegionHatC f cand W hne)} := by
  classical
  set S : Set (ballotSubmodule cand) :=
    {v | (v : VectorR C) ∈ toRealVector '' winnerRegionHatC f cand W hne}
  have himage :
      ((fun v : ballotSubmodule cand => (v : VectorR C)) '' S) =
        toRealVector '' winnerRegionHatC f cand W hne := by
    ext v
    constructor
    · rintro ⟨v', hv', rfl⟩
      exact hv'
    · rintro ⟨q, hq, rfl⟩
      rcases hq with ⟨hqzero, hqW⟩
      refine ⟨⟨toRealVector q, IsBallotVector.toRealVector cand hqzero⟩, ?_, rfl⟩
      exact ⟨q, ⟨hqzero, hqW⟩, rfl⟩
  intro v hv
  have hv' : v ∈ interior (closure S) := by
    have hclosure :=
      winnerRegionRealHatC_sub_eq_closure (f := f) (cand := cand) (W := W) (hne := hne)
    simpa [hclosure] using hv
  have hmono :
      interior (closure S) ⊆ interior (closure (convexHull ℝ S)) :=
    interior_mono (closure_mono (subset_convexHull ℝ S))
  have hinside : interior (closure (convexHull ℝ S)) ⊆ convexHull ℝ S := by
    intro x hx
    let e := ballotSubmodule_equiv cand
    let h := ballotSubmodule_homeomorph cand
    have himage_convexHull :
        h '' convexHull ℝ S = convexHull ℝ (h '' S) := by
      change
        e.toLinearMap '' convexHull ℝ S = convexHull ℝ (e.toLinearMap '' S)
      rw [LinearMap.image_convexHull]
    have hx' : h x ∈ interior (closure (convexHull ℝ (h '' S))) := by
      have hx' : h x ∈ h '' interior (closure (convexHull ℝ S)) := ⟨x, hx, rfl⟩
      have hx'' : h x ∈ interior (h '' closure (convexHull ℝ S)) := by
        simpa using (by
          simpa [Homeomorph.image_interior] using hx')
      have hx''' : h x ∈ interior (closure (h '' convexHull ℝ S)) := by
        simpa [Homeomorph.image_closure] using hx''
      simpa [himage_convexHull] using hx'''
    have hx'' :
        h x ∈ convexHull ℝ (h '' S) :=
      (convexHull_interior_closure_subset (E := BallotIndex cand → ℝ) (s := h '' S)) hx'
    have hx''' : x ∈ h.symm '' convexHull ℝ (h '' S) := by
      refine ⟨h x, hx'', ?_⟩
      simp [h]
    have himage_symm :
        h.symm '' convexHull ℝ (h '' S) = convexHull ℝ S := by
      have himage_symm' : e.symm.toLinearMap '' (e.toLinearMap '' S) = S := by
        ext y
        constructor
        · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hy
          refine ⟨e y, ⟨y, hy, rfl⟩, ?_⟩
          simp [e]
      have himage_symm'' :
          (fun a => e.symm a) '' ((fun a => e a) '' S) = S := by
        simpa using himage_symm'
      calc
        h.symm '' convexHull ℝ (h '' S)
            = e.symm.toLinearMap '' convexHull ℝ (e.toLinearMap '' S) := rfl
        _ = convexHull ℝ (e.symm.toLinearMap '' (e.toLinearMap '' S)) := by
            simpa using
              (LinearMap.image_convexHull (f := e.symm.toLinearMap) (s := e.toLinearMap '' S))
        _ = convexHull ℝ S := by simpa [himage_symm'']
    simpa [himage_symm] using hx'''
  have hv'' : v ∈ convexHull ℝ S := hinside (hmono hv')
  have hvimage :
      (v : VectorR C) ∈
        (Submodule.subtypeL (ballotSubmodule cand)).toLinearMap '' convexHull ℝ S := by
    exact ⟨v, hv'', rfl⟩
  have hv''' :
      (v : VectorR C) ∈
        convexHull ℝ ((fun v : ballotSubmodule cand => (v : VectorR C)) '' S) := by
    change
      (v : VectorR C) ∈
        convexHull ℝ ((Submodule.subtypeL (ballotSubmodule cand)).toLinearMap '' S)
    rw [← LinearMap.image_convexHull]
    exact hvimage
  simpa [Set.mem_setOf_eq, himage] using hv'''

lemma mem_winnerRegionHatC_of_mem_interior_winnerRegionRealHatC_sub
    (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) (v : Vector C)
    (hzero : IsBallotVector cand v)
    (hv :
      (⟨toRealVector v, IsBallotVector.toRealVector cand hzero⟩ : ballotSubmodule cand) ∈
        interior (winnerRegionRealHatC_sub f cand W hne)) :
    v ∈ winnerRegionHatC f cand W hne := by
  have hv' :
      (toRealVector v : VectorR C) ∈
        convexHull ℝ (toRealVector '' winnerRegionHatC f cand W hne) := by
    have hsubset :=
      interior_winnerRegionRealHatC_sub_subset_convexHull
        (f := f) (cand := cand) (W := W) (hne := hne)
    exact hsubset hv
  exact
    mem_winnerRegionHatC_of_mem_convexHull_toReal (f := f) (k := k) (cand := cand) (W := W)
      (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (v := v) hv'

lemma winnerRegionRealHatC_sub_closed (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) :
    IsClosed (winnerRegionRealHatC_sub f cand W hne) := by
  classical
  set S : Set (ballotSubmodule cand) :=
    {v | (v : VectorR C) ∈ toRealVector '' winnerRegionHatC f cand W hne}
  have hclosure :=
    winnerRegionRealHatC_sub_eq_closure (f := f) (cand := cand) (W := W) (hne := hne)
  simpa [hclosure, S] using (isClosed_closure : IsClosed (closure S))

lemma winnerRegionRealHatC_sub_convex (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (W : Finset C) (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    Convex ℝ (winnerRegionRealHatC_sub f cand W hne) := by
  classical
  let _ : Module ℚ (ballotSubmodule cand) :=
    Module.compHom (ballotSubmodule cand) (Rat.castHom ℝ)
  set S : Set (ballotSubmodule cand) :=
    {v | (v : VectorR C) ∈ toRealVector '' winnerRegionHatC f cand W hne}
  have hclosure :=
    winnerRegionRealHatC_sub_eq_closure (f := f) (cand := cand) (W := W) (hne := hne)
  have hconv_hat :
      Convex ℚ (winnerRegionHatC f cand W hne) :=
    winnerRegionHatC_convex (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hconv_S : Convex ℚ S := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨v1, hv1, hv1eq⟩
    rcases hy with ⟨v2, hv2, hv2eq⟩
    have hmem :
        a • v1 + b • v2 ∈ winnerRegionHatC f cand W hne :=
      hconv_hat hv1 hv2 ha hb hab
    refine ⟨a • v1 + b • v2, hmem, ?_⟩
    funext A
    have hA1 : (v1 A : ℝ) = ((x : VectorR C) A) := by
      simpa [toRealVector] using congrArg (fun f => f A) hv1eq
    have hA2 : (v2 A : ℝ) = ((y : VectorR C) A) := by
      simpa [toRealVector] using congrArg (fun f => f A) hv2eq
    have hsmul_x :
        (↑a * ((x : VectorR C) A)) = a • ((x : VectorR C) A) := by
      simpa [smul_eq_mul] using
        (Rat.cast_smul_eq_qsmul (R := ℝ) (q := a) (x := ((x : VectorR C) A)))
    have hsmul_y :
        (↑b * ((y : VectorR C) A)) = b • ((y : VectorR C) A) := by
      simpa [smul_eq_mul] using
        (Rat.cast_smul_eq_qsmul (R := ℝ) (q := b) (x := ((y : VectorR C) A)))
    calc
      (toRealVector (a • v1 + b • v2)) A =
          (↑a * ↑(v1 A) + ↑b * ↑(v2 A)) := by
        simp [toRealVector, Pi.smul_apply, smul_eq_mul]
      _ = (↑a * ((x : VectorR C) A) + ↑b * ((y : VectorR C) A)) := by
        simp [hA1, hA2]
      _ = a • ((x : VectorR C) A) + b • ((y : VectorR C) A) := by
        simpa [hsmul_x, hsmul_y]
      _ = ((a • x + b • y : ballotSubmodule cand) : VectorR C) A := by
        simp [Pi.smul_apply]
  have hconv_closure : Convex ℝ (closure S) :=
    convex_closure_of_convex_rat (s := S) hconv_S
  simpa [hclosure, S] using hconv_closure

lemma ratBallotSet_subset_union_realHatC (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hwf : Rule.WellFormed f k) :
    ratBallotSet cand ⊆ ⋃ W ∈ CommitteesC cand k, winnerRegionRealHatC f cand W hne := by
  intro v hv
  rcases exists_ratVector_of_mem_ratBallotSet (cand := cand) (v := v) hv with ⟨q, hqzero, hqeq⟩
  rcases winnerRegionHatC_cover (f := f) (k := k) (cand := cand) (v := q)
      (hzero := hqzero) (hne := hne) (hwf := hwf) with ⟨W, hW, hqW⟩
  have hmem : v ∈ winnerRegionRealHatC f cand W hne := by
    have hmem' :=
      winnerRegionHatC_toReal_mem (f := f) (cand := cand) (W := W) (hne := hne) (v := q) hqW
    simpa [hqeq] using hmem'
  refine Set.mem_iUnion.mpr ?_
  refine ⟨W, Set.mem_iUnion.mpr ?_⟩
  exact ⟨hW, hmem⟩

lemma realBallotSet_subset_union_realHatC (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hwf : Rule.WellFormed f k) :
    realBallotSet cand ⊆ ⋃ W ∈ CommitteesC cand k, winnerRegionRealHatC f cand W hne := by
  have hclosed :
      IsClosed (⋃ W ∈ CommitteesC cand k, winnerRegionRealHatC f cand W hne) := by
    refine isClosed_biUnion_finset ?_
    intro W hW
    exact winnerRegionRealHatC_closed (f := f) (cand := cand) (W := W) (hne := hne)
  have hrat :
      ratBallotSet cand ⊆ ⋃ W ∈ CommitteesC cand k, winnerRegionRealHatC f cand W hne :=
    ratBallotSet_subset_union_realHatC (f := f) (k := k) (cand := cand) (hne := hne) (hwf := hwf)
  have hclosure :
      closure (ratBallotSet cand) ⊆ ⋃ W ∈ CommitteesC cand k, winnerRegionRealHatC f cand W hne :=
    closure_minimal hrat hclosed
  simpa [closure_ratBallotSet (cand := cand)] using hclosure

lemma winnerRegionRealHatC_sub_union_univ (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hwf : Rule.WellFormed f k) :
    (⋃ W ∈ CommitteesC cand k, winnerRegionRealHatC_sub f cand W hne) = Set.univ := by
  classical
  set U : Set (VectorR C) :=
    ⋃ W ∈ CommitteesC cand k, winnerRegionRealHatC f cand W hne
  have hU : realBallotSet cand ⊆ U :=
    realBallotSet_subset_union_realHatC (f := f) (k := k) (cand := cand) (hne := hne) (hwf := hwf)
  have hpre :
      (fun v : ballotSubmodule cand => (v : VectorR C)) ⁻¹' U =
        ⋃ W ∈ CommitteesC cand k, winnerRegionRealHatC_sub f cand W hne := by
    ext v
    simp [winnerRegionRealHatC_sub, U]
  ext v
  constructor
  · intro _
    simp
  · intro _
    have hvreal : (v : VectorR C) ∈ realBallotSet cand :=
      (mem_realBallotSet_iff (cand := cand)).2 v.property
    have hvU : (v : VectorR C) ∈ U := hU hvreal
    have : v ∈ (fun v : ballotSubmodule cand => (v : VectorR C)) ⁻¹' U := by
      simpa using hvU
    simpa [hpre] using this

lemma exists_winnerRegionRealHatC_sub_nonempty_interior (f : Rule ℕ C) (k : ℕ)
    (cand : Finset C) (hne : (ballotSpaceC cand).Nonempty) (hwf : Rule.WellFormed f k) :
    ∃ W ∈ CommitteesC cand k,
      (interior (winnerRegionRealHatC_sub f cand W hne)).Nonempty := by
  classical
  set S : Set (Finset C) := (CommitteesC cand k : Set (Finset C))
  have hclosed :
      ∀ W ∈ S, IsClosed (winnerRegionRealHatC_sub f cand W hne) := by
    intro W hW
    exact winnerRegionRealHatC_sub_closed (f := f) (cand := cand) (W := W) (hne := hne)
  have hcount : S.Countable := (CommitteesC cand k).countable_toSet
  have hU :
      (⋃ W ∈ S, winnerRegionRealHatC_sub f cand W hne) = Set.univ := by
    simpa [S] using
      (winnerRegionRealHatC_sub_union_univ (f := f) (k := k) (cand := cand) (hne := hne)
        (hwf := hwf))
  have hdense :
      Dense (⋃ W ∈ S, interior (winnerRegionRealHatC_sub f cand W hne)) :=
    dense_biUnion_interior_of_closed (S := S)
      (f := fun W => winnerRegionRealHatC_sub f cand W hne) hclosed hcount hU
  have hnonempty :
      (⋃ W ∈ S, interior (winnerRegionRealHatC_sub f cand W hne)).Nonempty := by
    have : Nonempty (ballotSubmodule cand) := ⟨0⟩
    exact hdense.nonempty
  rcases hnonempty with ⟨x, hx⟩
  rcases Set.mem_iUnion.mp hx with ⟨W, hxW⟩
  rcases Set.mem_iUnion.mp hxW with ⟨hW, hxmem⟩
  exact ⟨W, hW, ⟨x, hxmem⟩⟩

lemma winnerRegionRealHatC_sub_interior_nonempty (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hwf : Rule.WellFormed f k)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) {W : Finset C}
    (hW : W ∈ CommitteesC cand k) :
    (interior (winnerRegionRealHatC_sub f cand W hne)).Nonempty := by
  classical
  rcases
      exists_winnerRegionRealHatC_sub_nonempty_interior (f := f) (k := k) (cand := cand)
        (hne := hne) (hwf := hwf) with ⟨W0, hW0, hne0⟩
  rcases (mem_CommitteesC_iff (cand := cand) (W := W0) (k := k)).1 hW0 with
    ⟨hW0sub, hW0card⟩
  rcases (mem_CommitteesC_iff (cand := cand) (W := W) (k := k)).1 hW with
    ⟨hWsub, hWcard⟩
  have hcard : W0.card = W.card := by
    calc
      W0.card = k := hW0card
      _ = W.card := hWcard.symm
  rcases exists_perm_map_committee cand W0 W hW0sub hWsub hcard with
    ⟨τ, hτW, hτcand⟩
  let hhomeo := permuteVectorR_sub_homeomorph (cand := cand) (τ := τ) hτcand
  have himage :
      hhomeo '' winnerRegionRealHatC_sub f cand W0 hne =
        winnerRegionRealHatC_sub f cand W hne := by
    ext v
    constructor
    · rintro ⟨v0, hv0, rfl⟩
      have hv0' : (v0 : VectorR C) ∈ winnerRegionRealHatC f cand W0 hne := hv0
      have hv0'' :
          permuteVectorR τ (v0 : VectorR C) ∈
            winnerRegionRealHatC f cand (permuteCommittee τ W0) hne :=
        winnerRegionRealHatC_neutral_fix (f := f) (k := k) (cand := cand) (W := W0)
          (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
          (τ := τ) (hCand := hτcand) (hwf := hwf) (v := (v0 : VectorR C)) hv0'
      have hv0''' :
          permuteVectorR τ (v0 : VectorR C) ∈ winnerRegionRealHatC f cand W hne := by
        simpa [hτW] using hv0''
      simpa [winnerRegionRealHatC_sub] using hv0'''
    · intro hv
      have hτcand' : cand.image τ.symm = cand := by
        have h := congrArg (Finset.image τ.symm) hτcand
        simpa [Finset.image_image, Function.comp] using h.symm
      have hτW' : permuteCommittee τ.symm W = W0 := by
        have h := permuteCommittee_symm (τ := τ.symm) (W := W0)
        simpa [hτW] using h
      have hv' : (v : VectorR C) ∈ winnerRegionRealHatC f cand W hne := hv
      have hv'' :
          permuteVectorR τ.symm (v : VectorR C) ∈
            winnerRegionRealHatC f cand (permuteCommittee τ.symm W) hne :=
        winnerRegionRealHatC_neutral_fix (f := f) (k := k) (cand := cand) (W := W)
          (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
          (τ := τ.symm) (hCand := hτcand') (hwf := hwf) (v := (v : VectorR C)) hv'
      have hv''' :
          permuteVectorR τ.symm (v : VectorR C) ∈ winnerRegionRealHatC f cand W0 hne := by
        simpa [hτW'] using hv''
      refine ⟨⟨permuteVectorR τ.symm (v : VectorR C), ?_⟩, ?_, ?_⟩
      · have h := IsBallotVector.permuteR (cand := cand) (τ := τ.symm)
          (v := (v : VectorR C)) v.property
        simpa [hτcand'] using h
      · simpa [winnerRegionRealHatC_sub] using hv'''
      · ext A
        have hsymm := permuteVectorR_symm (τ := τ.symm) (v := (v : VectorR C))
        simpa using congrArg (fun f => f A) hsymm
  rcases hne0 with ⟨x, hx⟩
  have hxmem : hhomeo x ∈ hhomeo '' interior (winnerRegionRealHatC_sub f cand W0 hne) :=
    ⟨x, hx, rfl⟩
  have himage' :
      hhomeo '' interior (winnerRegionRealHatC_sub f cand W0 hne) =
        interior (winnerRegionRealHatC_sub f cand W hne) := by
    simpa [himage] using
      (Homeomorph.image_interior hhomeo (winnerRegionRealHatC_sub f cand W0 hne))
  have hx' : hhomeo x ∈ interior (winnerRegionRealHatC_sub f cand W hne) := by
    simpa [himage'] using hxmem
  exact ⟨hhomeo x, hx'⟩

lemma winnerRegionRealHatC_sub_smul_eq (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (W : Finset C) (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    {r : ℝ} (hr : 0 < r) :
    (r : ℝ) • winnerRegionRealHatC_sub f cand W hne =
      winnerRegionRealHatC_sub f cand W hne := by
  classical
  set S : Set (ballotSubmodule cand) :=
    {v | (v : VectorR C) ∈ toRealVector '' winnerRegionHatC f cand W hne}
  have hclosure :=
    winnerRegionRealHatC_sub_eq_closure (f := f) (cand := cand) (W := W) (hne := hne)
  have hS_smul_rat : ∀ {q : ℚ}, 0 < q → (q : ℝ) • S ⊆ S := by
    intro q hq x hx
    rcases hx with ⟨s, hs, rfl⟩
    rcases hs with ⟨v, hv, hvEq⟩
    have hv' :
        (q • v) ∈ winnerRegionHatC f cand W hne :=
      winnerRegionHatC_ratScale_pos (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
        (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
        (v := v) hv q hq
    refine ⟨q • v, hv', ?_⟩
    funext A
    have hA : (s : VectorR C) A = (v A : ℝ) := by
      simpa [toRealVector] using congrArg (fun f => f A) hvEq.symm
    simp [toRealVector, Pi.smul_apply, smul_eq_mul, hA]
  have hsmul_S : ∀ {r : ℝ}, 0 < r → (r : ℝ) • S ⊆ closure S := by
    intro r hr x hx
    rcases hx with ⟨s, hs, rfl⟩
    let g : ℝ → ballotSubmodule cand := fun t => t • s
    set Qpos : Set ℝ :=
      Set.range (fun q : {q : ℚ // 0 < q} => (q : ℝ))
    have hQposmem : r ∈ closure Qpos := by
      refine Metric.mem_closure_iff.2 ?_
      intro ε hε
      have hlt : max (0 : ℝ) (r - ε) < r + ε := by
        by_cases hpos : 0 ≤ r - ε
        · have hmax : max (0 : ℝ) (r - ε) = r - ε := max_eq_right hpos
          have : (r - ε : ℝ) < r + ε := by linarith
          simpa [hmax] using this
        · have hmax : max (0 : ℝ) (r - ε) = 0 := max_eq_left (le_of_not_ge hpos)
          have : (0 : ℝ) < r + ε := by linarith
          simpa [hmax] using this
      obtain ⟨q, hq⟩ := exists_rat_btwn hlt
      have hqpos : (0 : ℝ) < q :=
        lt_of_le_of_lt (le_max_left _ _) hq.1
      have hqleft : (r - ε : ℝ) < q :=
        lt_of_le_of_lt (le_max_right _ _) hq.1
      have hqright : (q : ℝ) < r + ε := hq.2
      have hqabs : |(q : ℝ) - r| < ε := by
        have h1 : -(ε : ℝ) < (q : ℝ) - r := by linarith [hqleft]
        have h2 : (q : ℝ) - r < ε := by linarith [hqright]
        exact (abs_lt).2 ⟨h1, h2⟩
      have hdist : dist (q : ℝ) r < ε := by
        simpa [Real.dist_eq] using hqabs
      let qpos : {q : ℚ // 0 < q} := ⟨q, by exact_mod_cast hqpos⟩
      refine ⟨qpos, ?_, ?_⟩
      · simp [Qpos]
      · simpa [dist_comm] using hdist
    have hmap : Set.MapsTo g Qpos (closure S) := by
      intro t ht
      rcases ht with ⟨q, rfl⟩
      have hsubset :=
        hS_smul_rat (q := (q : ℚ)) (by simpa using q.property)
      have : (q : ℝ) • s ∈ (q : ℝ) • S := ⟨s, hs, rfl⟩
      exact subset_closure (hsubset this)
    have hcont : Continuous g := by
      simpa using (continuous_id.smul continuous_const)
    have hmem : g r ∈ closure (closure S) :=
      map_mem_closure (f := g) (s := Qpos) (t := closure S) hcont hQposmem hmap
    simpa [closure_closure] using hmem
  have hsmul_closure : ∀ {r : ℝ}, 0 < r → (r : ℝ) • closure S ⊆ closure S := by
    intro r hr x hx
    rcases hx with ⟨v, hv, rfl⟩
    have hmap : Set.MapsTo (fun x => (r : ℝ) • x) S (closure S) := by
      intro s hs
      have : (r : ℝ) • s ∈ (r : ℝ) • S := ⟨s, hs, rfl⟩
      exact hsmul_S (r := r) hr this
    have hcont : Continuous fun x : ballotSubmodule cand => (r : ℝ) • x := by
      simpa using (continuous_const.smul continuous_id)
    have hmem : (r : ℝ) • v ∈ closure (closure S) :=
      map_mem_closure (f := fun x => (r : ℝ) • x) (s := S) (t := closure S) hcont hv hmap
    simpa [closure_closure] using hmem
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ (r : ℝ) • closure S := by
      simpa [hclosure] using hx
    have hx'' : x ∈ closure S := hsmul_closure (r := r) hr hx'
    simpa [hclosure] using hx''
  · intro x hx
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr
    have hpos : 0 < (1 / r : ℝ) := by
      exact one_div_pos.mpr hr
    have hsmul_inv : (1 / r : ℝ) • closure S ⊆ closure S :=
      hsmul_closure (r := 1 / r) hpos
    have hx' : (1 / r : ℝ) • x ∈ closure S :=
      hsmul_inv ⟨x, (by simpa [hclosure] using hx), rfl⟩
    have hx'' : x ∈ (r : ℝ) • closure S := by
      refine ⟨(1 / r : ℝ) • x, hx', ?_⟩
      calc
        (r : ℝ) • ((1 / r : ℝ) • x) = (r * (1 / r : ℝ)) • x := by
          simp [smul_smul]
        _ = (1 : ℝ) • x := by
          field_simp [hrne]
        _ = x := by simp
    simpa [hclosure] using hx''

lemma winnerRegionRealHatC_sub_interior_smul (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (W : Finset C) (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    {r : ℝ} (hr : 0 < r) :
    (r : ℝ) • interior (winnerRegionRealHatC_sub f cand W hne) =
      interior (winnerRegionRealHatC_sub f cand W hne) := by
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr
  have h := interior_smul₀ (c := (r : ℝ))
    (s := winnerRegionRealHatC_sub f cand W hne) hrne
  simpa [winnerRegionRealHatC_sub_smul_eq (f := f) (k := k) (cand := cand) (W := W)
    (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
    (r := r) hr] using h.symm

lemma winnerRegionRealHatC_sub_disjoint_interior (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (W1 W2 : Finset C) (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) (hW1 : W1 ∈ CommitteesC cand k)
    (hW2 : W2 ∈ CommitteesC cand k) (hneq : W1 ≠ W2) :
    Disjoint (interior (winnerRegionRealHatC_sub f cand W1 hne))
      (interior (winnerRegionRealHatC_sub f cand W2 hne)) := by
  classical
  have hW1' := (mem_CommitteesC_iff (cand := cand) (W := W1) (k := k)).1 hW1
  refine Set.disjoint_left.2 ?_
  intro x hx1 hx2
  have hopen :
      IsOpen
        (interior (winnerRegionRealHatC_sub f cand W1 hne) ∩
          interior (winnerRegionRealHatC_sub f cand W2 hne)) := by
    exact isOpen_interior.inter isOpen_interior
  have hne' :
      (interior (winnerRegionRealHatC_sub f cand W1 hne) ∩
        interior (winnerRegionRealHatC_sub f cand W2 hne)).Nonempty :=
    ⟨x, ⟨hx1, hx2⟩⟩
  rcases exists_ratBallot_in_open_submodule (cand := cand)
      (U :=
        interior (winnerRegionRealHatC_sub f cand W1 hne) ∩
          interior (winnerRegionRealHatC_sub f cand W2 hne))
      (hopen := hopen) (hne := hne') with ⟨q, hqzero, hqmem⟩
  have hqmem1 :
      (⟨toRealVector q, IsBallotVector.toRealVector cand hqzero⟩ : ballotSubmodule cand) ∈
        interior (winnerRegionRealHatC_sub f cand W1 hne) := by
    exact hqmem.1
  have hqmem2 :
      (⟨toRealVector q, IsBallotVector.toRealVector cand hqzero⟩ : ballotSubmodule cand) ∈
        interior (winnerRegionRealHatC_sub f cand W2 hne) := by
    exact hqmem.2
  have hqW1 :
      q ∈ winnerRegionHatC f cand W1 hne :=
    mem_winnerRegionHatC_of_mem_interior_winnerRegionRealHatC_sub
      (f := f) (k := k) (cand := cand) (W := W1) (hne := hne) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) (v := q)
      (hzero := hqzero) hqmem1
  have hqW2 :
      q ∈ winnerRegionHatC f cand W2 hne :=
    mem_winnerRegionHatC_of_mem_interior_winnerRegionRealHatC_sub
      (f := f) (k := k) (cand := cand) (W := W2) (hne := hne) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) (v := q)
      (hzero := hqzero) hqmem2
  rcases hqW1 with ⟨hqzero1, hqW1⟩
  rcases hqW2 with ⟨hqzero2, hqW2⟩
  rcases hW1' with ⟨hW1sub, hW1card⟩
  rcases hnon W1 hW1sub hW1card with ⟨P, hPcand, hPf⟩
  subst hPcand
  have hbcP : Rule.BallotCountInvariant f P.candidates := by
    simpa using hbc
  have hneP : (ballotSpaceC P.candidates).Nonempty :=
    ballotSpaceC_nonempty_of_profile P
  have hW1P : W1 ∈ f P := by
    simpa [hPf]
  have hmemA' :
      profileVectorRat P ∈
        winnerRegionHatC f P.candidates W1 (ballotSpaceC_nonempty_of_profile P) :=
    mem_winnerRegionHatC (f := f) (k := k) (P := P) (W := W1) (hW := hW1P)
      (hbc := hbcP) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hwf := hwf)
  have hmemA :
      profileVectorRat P ∈ winnerRegionHatC f P.candidates W1 hne := by
    have hEq :=
      winnerRegionHatC_eq_of_hne (f := f) (k := k) (cand := P.candidates) (W := W1)
        (hne1 := ballotSpaceC_nonempty_of_profile P) (hne2 := hne) (hanon := hanon)
        (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
    simpa [hEq] using hmemA'
  rcases hmemA with ⟨hzeroA, hW1A⟩
  set v0 : ballotSubmodule P.candidates :=
    ⟨toRealVector q, IsBallotVector.toRealVector P.candidates hqzero⟩
  set vA : ballotSubmodule P.candidates :=
    ⟨toRealVector (profileVectorRat P), IsBallotVector.toRealVector P.candidates hzeroA⟩
  have hv0mem :
      v0 ∈ interior (winnerRegionRealHatC_sub f P.candidates W2 hne) := by
    simpa [v0] using hqmem2
  set u : ballotSubmodule P.candidates := vA - v0
  by_cases hnorm : u = 0
  · have hvAeq : vA = v0 := by
      have : vA - v0 = 0 := by
        simpa [u] using hnorm
      exact sub_eq_zero.mp this
    have hqW2' : W2 ∈ gHat f P.candidates q hqzero hne := hqW2
    have hW1A' : W1 ∈ gHat f P.candidates (profileVectorRat P) hzeroA hne := hW1A
    have hqW2'' : W2 ∈ gHat f P.candidates (profileVectorRat P) hzeroA hne := by
      have : toRealVector (profileVectorRat P) = toRealVector q := by
        simpa [vA, v0] using congrArg Subtype.val hvAeq
      have hqeq : profileVectorRat P = q := by
        funext A
        apply Rat.cast_injective (α := ℝ)
        exact congrArg (fun f => f A) this
      simpa [hqeq] using hqW2'
    have hqmemP :
        profileVectorRat P ∈ winnerRegionHatC f P.candidates W2 hne := by
      exact ⟨hzeroA, hqW2''⟩
    have hEq :=
      winnerRegionHatC_eq_of_hne (f := f) (k := k) (cand := P.candidates) (W := W2)
        (hne1 := hne) (hne2 := hneP) (hanon := hanon) (hcons := hcons) (hneu := hneu)
        (hbc := hbc) (hwf := hwf)
    have hqmemP' :
        profileVectorRat P ∈
          winnerRegionHatC f P.candidates W2 (ballotSpaceC_nonempty_of_profile P) := by
      have hEqP' :=
        winnerRegionHatC_eq_of_hne (f := f) (k := k) (cand := P.candidates) (W := W2)
          (hne1 := hne) (hne2 := ballotSpaceC_nonempty_of_profile P) (hanon := hanon)
          (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      simpa [hEqP'] using hqmemP
    have hW2in : W2 ∈ f P :=
      (winnerRegionHatC_profile_iff (f := f) (k := k) (P := P) (W := W2)
        (hbc := hbcP) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hwf := hwf)).1 hqmemP'
    have : W2 = W1 := by
      simpa [hPf] using hW2in
    exact (hneq this.symm).elim
  · have hVnhds :
        (fun t : ℝ => v0 + t • u) ⁻¹'
          interior (winnerRegionRealHatC_sub f P.candidates W2 hne) ∈ nhds (0 : ℝ) := by
      have hcont : Continuous fun t : ℝ => v0 + t • u := by
        simpa using (continuous_const.add (continuous_id.smul continuous_const))
      have hVopen :
          IsOpen
            ((fun t : ℝ => v0 + t • u) ⁻¹'
              interior (winnerRegionRealHatC_sub f P.candidates W2 hne)) :=
        isOpen_interior.preimage hcont
      have hVmem :
          (0 : ℝ) ∈
            (fun t : ℝ => v0 + t • u) ⁻¹'
              interior (winnerRegionRealHatC_sub f P.candidates W2 hne) := by
        simpa [hv0mem]
      exact IsOpen.mem_nhds hVopen hVmem
    rcases Metric.mem_nhds_iff.mp hVnhds with ⟨ε, hεpos, hball⟩
    have hδpos : 0 < min 1 ε := by
      exact lt_min (by norm_num) hεpos
    rcases exists_rat_btwn hδpos with ⟨r, hrpos, hrlt⟩
    have hrpos' : 0 < (r : ℝ) := by exact_mod_cast hrpos
    have hrlt1 : (r : ℝ) < 1 := (lt_min_iff.mp hrlt).1
    have hrltε : (r : ℝ) < ε := (lt_min_iff.mp hrlt).2
    set w0 : ballotSubmodule P.candidates := v0 + (r : ℝ) • u
    have hw0mem :
        w0 ∈ interior (winnerRegionRealHatC_sub f P.candidates W2 hne) := by
      have hrltε_norm : ‖(r : ℝ)‖ < ε := by
        have hnonneg : (0 : ℝ) ≤ (r : ℝ) := le_of_lt hrpos'
        calc
          ‖(r : ℝ)‖ = |(r : ℝ)| := Real.norm_eq_abs _
          _ = (r : ℝ) := abs_of_nonneg hnonneg
          _ < ε := hrltε
      have hdist : dist (r : ℝ) 0 < ε := by
        simpa [dist_eq_norm] using hrltε_norm
      have hrmem : (r : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
        simpa [Metric.mem_ball] using hdist
      have hmem :
          (r : ℝ) ∈
            (fun t : ℝ => v0 + t • u) ⁻¹'
              interior (winnerRegionRealHatC_sub f P.candidates W2 hne) :=
        hball hrmem
      simpa [w0] using hmem
    have hrposQ : 0 < r := by exact_mod_cast hrpos'
    have hrposQ' : 0 < 1 - r := by
      have : (0 : ℝ) < 1 - (r : ℝ) := by linarith
      exact_mod_cast this
    set qcomb : Vector C := (1 - r) • q + r • profileVectorRat P
    have hqcomb_zero : IsBallotVector P.candidates qcomb := by
      intro A hA
      simp [qcomb, hqzero A hA, hzeroA A hA]
    have hw0eq :
        (⟨toRealVector qcomb, IsBallotVector.toRealVector P.candidates hqcomb_zero⟩ :
            ballotSubmodule P.candidates) = w0 := by
      apply Subtype.ext
      funext A
      simp [w0, u, v0, vA, qcomb, toRealVector, Pi.add_apply, Pi.smul_apply]
      ring
    have hqcomb_mem :
        qcomb ∈ winnerRegionHatC f P.candidates W2 hne := by
      have hw0mem' :
          (⟨toRealVector qcomb, IsBallotVector.toRealVector P.candidates hqcomb_zero⟩ :
              ballotSubmodule P.candidates) ∈
            interior (winnerRegionRealHatC_sub f P.candidates W2 hne) := by
        simpa [hw0eq] using hw0mem
      exact
        mem_winnerRegionHatC_of_mem_interior_winnerRegionRealHatC_sub
          (f := f) (k := k) (cand := P.candidates) (W := W2) (hne := hne) (hanon := hanon)
          (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) (v := qcomb)
          (hzero := hqcomb_zero) hw0mem'
    rcases hqcomb_mem with ⟨hqcomb_zero', hqcombW2⟩
    have hq1 :
        (1 - r) • q ∈ winnerRegionHatC f P.candidates W1 hne :=
      winnerRegionHatC_ratScale_pos (f := f) (k := k) (cand := P.candidates) (W := W1) (hne := hne)
        (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
        (v := q) ⟨hqzero1, hqW1⟩ (r := (1 - r)) hrposQ'
    have hq2 :
        r • profileVectorRat P ∈ winnerRegionHatC f P.candidates W1 hne :=
      winnerRegionHatC_ratScale_pos (f := f) (k := k) (cand := P.candidates) (W := W1) (hne := hne)
        (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
        (v := profileVectorRat P) ⟨hzeroA, hW1A⟩ (r := r) hrposQ
    rcases hq1 with ⟨hq1zero, hq1W1⟩
    rcases hq2 with ⟨hq2zero, hq2W1⟩
    have hinter :
        (gHat f P.candidates ((1 - r) • q) hq1zero hne ∩
          gHat f P.candidates (r • profileVectorRat P) hq2zero hne).Nonempty := by
      exact ⟨W1, Finset.mem_inter.mpr ⟨hq1W1, hq2W1⟩⟩
    have hEq :=
      gHat_consistent (f := f) (cand := P.candidates) (k := k) (q1 := (1 - r) • q)
        (q2 := r • profileVectorRat P) (hzero1 := hq1zero) (hzero2 := hq2zero)
        (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
        (hwf := hwf) hinter
    have hqcombW2' :
        W2 ∈ gHat f P.candidates qcomb hqcomb_zero' hne := hqcombW2
    have hqcombW2'' :
        W2 ∈ gHat f P.candidates ((1 - r) • q + r • profileVectorRat P)
          (by
            intro A hA
            simp [hq1zero A hA, hq2zero A hA]) hne := by
      simpa [qcomb] using hqcombW2'
    have hqcombW2''' :
        W2 ∈ gHat f P.candidates ((1 - r) • q) hq1zero hne ∩
          gHat f P.candidates (r • profileVectorRat P) hq2zero hne := by
      simpa [hEq] using hqcombW2''
    have hq2W2 : W2 ∈ gHat f P.candidates (r • profileVectorRat P) hq2zero hne :=
      (Finset.mem_inter.mp hqcombW2''').2
    have hq2mem :
        r • profileVectorRat P ∈ winnerRegionHatC f P.candidates W2 hne :=
      ⟨hq2zero, hq2W2⟩
    have hrinvpos : 0 < (1 / r : ℚ) := by
      exact one_div_pos.mpr hrposQ
    have hq2mem' :
        profileVectorRat P ∈ winnerRegionHatC f P.candidates W2 hne := by
      have hscale :=
        winnerRegionHatC_ratScale_pos (f := f) (k := k) (cand := P.candidates) (W := W2) (hne := hne)
          (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
          (v := r • profileVectorRat P) hq2mem (r := (1 / r)) hrinvpos
      have hrne : (r : ℚ) ≠ 0 := ne_of_gt hrposQ
      simpa [smul_smul, hrne] using hscale
    have hEq :=
      winnerRegionHatC_eq_of_hne (f := f) (k := k) (cand := P.candidates) (W := W2)
        (hne1 := hne) (hne2 := hneP) (hanon := hanon) (hcons := hcons) (hneu := hneu)
        (hbc := hbc) (hwf := hwf)
    have hq2memP :
        profileVectorRat P ∈ winnerRegionHatC f P.candidates W2 hneP := by
      simpa [hEq] using hq2mem'
    have hq2memP' :
        profileVectorRat P ∈
          winnerRegionHatC f P.candidates W2 (ballotSpaceC_nonempty_of_profile P) := by
      have hEqP' :=
        winnerRegionHatC_eq_of_hne (f := f) (k := k) (cand := P.candidates) (W := W2)
          (hne1 := hneP) (hne2 := ballotSpaceC_nonempty_of_profile P) (hanon := hanon)
          (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      simpa [hEqP'] using hq2memP
    have hW2in : W2 ∈ f P :=
      (winnerRegionHatC_profile_iff (f := f) (k := k) (P := P) (W := W2)
        (hbc := hbcP) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hwf := hwf)).1 hq2memP'
    have : W2 = W1 := by
      simpa [hPf] using hW2in
    exact (hneq this.symm).elim

lemma winnerRegionRealHatC_sub_separating (f : Rule ℕ C) (cand : Finset C)
    (W1 W2 : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (hdisj :
      Disjoint (interior (winnerRegionRealHatC_sub f cand W1 hne))
        (interior (winnerRegionRealHatC_sub f cand W2 hne)))
    (hne1 : (interior (winnerRegionRealHatC_sub f cand W1 hne)).Nonempty)
    (hne2 : (interior (winnerRegionRealHatC_sub f cand W2 hne)).Nonempty)
    (hconv1 : Convex ℝ (winnerRegionRealHatC_sub f cand W1 hne))
    (hconv2 : Convex ℝ (winnerRegionRealHatC_sub f cand W2 hne))
    (hsmul1 :
      ∀ {r : ℝ}, 0 < r →
        (r : ℝ) • interior (winnerRegionRealHatC_sub f cand W1 hne) =
          interior (winnerRegionRealHatC_sub f cand W1 hne))
    (hsmul2 :
      ∀ {r : ℝ}, 0 < r →
        (r : ℝ) • interior (winnerRegionRealHatC_sub f cand W2 hne) =
          interior (winnerRegionRealHatC_sub f cand W2 hne)) :
    ∃ φ : StrongDual ℝ (ballotSubmodule cand),
      (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ φ v) ∧
      (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, φ v ≤ 0) ∧ φ ≠ 0 := by
  classical
  set S1 := winnerRegionRealHatC_sub f cand W1 hne
  set S2 := winnerRegionRealHatC_sub f cand W2 hne
  have hconv1' : Convex ℝ (interior S1) := hconv1.interior
  have hconv2' : Convex ℝ (interior S2) := hconv2.interior
  have hopen1 : IsOpen (interior S1) := isOpen_interior
  have hopen2 : IsOpen (interior S2) := isOpen_interior
  obtain ⟨φ, u, hlt, hgt⟩ :=
    geometric_hahn_banach_open_open (s := interior S1) (t := interior S2)
      hconv1' hopen1 hconv2' hopen2 (by simpa [S1, S2] using hdisj)
  have hle0 : u ≤ 0 := by
    by_contra hu
    have hu' : 0 < u := lt_of_not_ge hu
    rcases hne2 with ⟨b, hb⟩
    have hb' : b ∈ interior S2 := by simpa [S2] using hb
    have hbgt : u < φ b := hgt b hb'
    have hbpos : 0 < φ b := lt_trans hu' hbgt
    let t : ℝ := u / (2 * φ b)
    have htpos : 0 < t := by
      have hden : 0 < 2 * φ b := by linarith
      exact div_pos hu' hden
    have hscale :
        t • b ∈ interior S2 := by
      have hscale' :
          (t : ℝ) • interior S2 = interior S2 := by
        simpa [S2] using (hsmul2 (r := t) htpos)
      have : t • b ∈ (t : ℝ) • interior S2 := ⟨b, hb', rfl⟩
      simpa [hscale'] using this
    have hineq := hgt _ hscale
    have hphi : φ (t • b) = t * φ b := by
      simpa using (φ.map_smulₛₗ t b)
    have hcalc : t * φ b = u / 2 := by
      dsimp [t]
      field_simp [hbpos.ne']
    have : u < u / 2 := by
      simpa [hphi, hcalc] using hineq
    linarith
  have hge0 : 0 ≤ u := by
    by_contra hu
    have hu' : u < 0 := lt_of_not_ge hu
    rcases hne1 with ⟨a, ha⟩
    have ha' : a ∈ interior S1 := by simpa [S1] using ha
    have halt : φ a < u := hlt a ha'
    have haneg : φ a < 0 := lt_trans halt hu'
    let t : ℝ := u / (2 * φ a)
    have htpos : 0 < t := by
      have hden : 2 * φ a < 0 := by linarith
      exact div_pos_of_neg_of_neg hu' hden
    have hscale :
        t • a ∈ interior S1 := by
      have hscale' :
          (t : ℝ) • interior S1 = interior S1 := by
        simpa [S1] using (hsmul1 (r := t) htpos)
      have : t • a ∈ (t : ℝ) • interior S1 := ⟨a, ha', rfl⟩
      simpa [hscale'] using this
    have hineq := hlt _ hscale
    have hphi : φ (t • a) = t * φ a := by
      simpa using (φ.map_smulₛₗ t a)
    have hcalc : t * φ a = u / 2 := by
      dsimp [t]
      field_simp [ne_of_lt haneg]
    have : u / 2 < u := by
      simpa [hphi, hcalc] using hineq
    linarith
  have hu0 : u = 0 := le_antisymm hle0 hge0
  have hlt0 : ∀ a ∈ interior S1, φ a < 0 := by
    intro a ha
    simpa [hu0] using hlt a ha
  have hgt0 : ∀ b ∈ interior S2, 0 < φ b := by
    intro b hb
    simpa [hu0] using hgt b hb
  have hφne : φ ≠ 0 := by
    intro hφ
    rcases hne1 with ⟨a, ha⟩
    have ha' : a ∈ interior S1 := by simpa [S1] using ha
    have := hlt0 a ha'
    simpa [hφ] using this
  have hclosed_le : IsClosed {v | φ v ≤ 0} := by
    have hclosed : IsClosed (Set.Iic (0 : ℝ)) := isClosed_Iic
    have hpre : IsClosed (φ ⁻¹' Set.Iic (0 : ℝ)) := IsClosed.preimage φ.continuous hclosed
    simpa [Set.preimage] using hpre
  have hclosed_ge : IsClosed {v | 0 ≤ φ v} := by
    have hclosed : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
    have hpre : IsClosed (φ ⁻¹' Set.Ici (0 : ℝ)) := IsClosed.preimage φ.continuous hclosed
    simpa [Set.preimage] using hpre
  have hsubset1 : interior S1 ⊆ {v | φ v ≤ 0} := by
    intro v hv
    exact le_of_lt (hlt0 v hv)
  have hsubset2 : interior S2 ⊆ {v | 0 ≤ φ v} := by
    intro v hv
    exact le_of_lt (hgt0 v hv)
  have hclosure1 :
      closure (interior S1) ⊆ {v | φ v ≤ 0} :=
    closure_minimal hsubset1 hclosed_le
  have hclosure2 :
      closure (interior S2) ⊆ {v | 0 ≤ φ v} :=
    closure_minimal hsubset2 hclosed_ge
  have hclosedS1 : IsClosed S1 :=
    winnerRegionRealHatC_sub_closed (f := f) (cand := cand) (W := W1) (hne := hne)
  have hclosedS2 : IsClosed S2 :=
    winnerRegionRealHatC_sub_closed (f := f) (cand := cand) (W := W2) (hne := hne)
  have hclosure1' :
      closure (interior S1) = S1 := by
    have h :=
      Convex.closure_interior_eq_closure_of_nonempty_interior (s := S1) hconv1
        (by simpa [S1] using hne1)
    simpa [IsClosed.closure_eq hclosedS1] using h
  have hclosure2' :
      closure (interior S2) = S2 := by
    have h :=
      Convex.closure_interior_eq_closure_of_nonempty_interior (s := S2) hconv2
        (by simpa [S2] using hne2)
    simpa [IsClosed.closure_eq hclosedS2] using h
  let ψ : StrongDual ℝ (ballotSubmodule cand) := -φ
  have hψne : ψ ≠ 0 := by
    intro hψ
    apply hφne
    simpa [ψ] using hψ
  refine ⟨ψ, ?_, ?_, hψne⟩
  · intro v hv
    have hv' : v ∈ {v | φ v ≤ 0} := by
      have : v ∈ closure (interior S1) := by
        simpa [hclosure1', S1] using hv
      exact hclosure1 this
    simpa [ψ] using hv'
  · intro v hv
    have hv' : v ∈ {v | 0 ≤ φ v} := by
      have : v ∈ closure (interior S2) := by
        simpa [hclosure2', S2] using hv
      exact hclosure2 this
    simpa [ψ] using hv'

lemma winnerRegionRealHatC_sub_separating_of_nonimposing (f : Rule ℕ C) (k : ℕ)
    (cand : Finset C) (W1 W2 : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) (hW1 : W1 ∈ CommitteesC cand k)
    (hW2 : W2 ∈ CommitteesC cand k) (hneq : W1 ≠ W2) :
    ∃ φ : StrongDual ℝ (ballotSubmodule cand),
      (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ φ v) ∧
      (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, φ v ≤ 0) ∧ φ ≠ 0 := by
  have hdisj :=
    winnerRegionRealHatC_sub_disjoint_interior (f := f) (k := k) (cand := cand)
      (W1 := W1) (W2 := W2) (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu)
      (hbc := hbc) (hwf := hwf) (hnon := hnon) hW1 hW2 hneq
  have hne1 :=
    winnerRegionRealHatC_sub_interior_nonempty (f := f) (k := k) (cand := cand) (W := W1)
      (hne := hne) (hwf := hwf) (hanon := hanon) (hcons := hcons) (hneu := hneu)
      (hbc := hbc) hW1
  have hne2 :=
    winnerRegionRealHatC_sub_interior_nonempty (f := f) (k := k) (cand := cand) (W := W2)
      (hne := hne) (hwf := hwf) (hanon := hanon) (hcons := hcons) (hneu := hneu)
      (hbc := hbc) hW2
  have hconv1 :=
    winnerRegionRealHatC_sub_convex (f := f) (k := k) (cand := cand) (W := W1) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hconv2 :=
    winnerRegionRealHatC_sub_convex (f := f) (k := k) (cand := cand) (W := W2) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hsmul1 :
      ∀ {r : ℝ}, 0 < r →
        (r : ℝ) • interior (winnerRegionRealHatC_sub f cand W1 hne) =
          interior (winnerRegionRealHatC_sub f cand W1 hne) := by
    intro r hr
    simpa using
      (winnerRegionRealHatC_sub_interior_smul (f := f) (k := k) (cand := cand) (W := W1)
        (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
        (hwf := hwf) (r := r) hr)
  have hsmul2 :
      ∀ {r : ℝ}, 0 < r →
        (r : ℝ) • interior (winnerRegionRealHatC_sub f cand W2 hne) =
          interior (winnerRegionRealHatC_sub f cand W2 hne) := by
    intro r hr
    simpa using
      (winnerRegionRealHatC_sub_interior_smul (f := f) (k := k) (cand := cand) (W := W2)
        (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
        (hwf := hwf) (r := r) hr)
  exact
    winnerRegionRealHatC_sub_separating (f := f) (cand := cand) (W1 := W1) (W2 := W2)
      (hne := hne) hdisj hne1 hne2 hconv1 hconv2 hsmul1 hsmul2

lemma jointHyperplane (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W1 W2 : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) (hW1 : W1 ∈ CommitteesC cand k)
    (hW2 : W2 ∈ CommitteesC cand k) (hneq : W1 ≠ W2) :
    ∃ φ : StrongDual ℝ (ballotSubmodule cand),
      (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ φ v) ∧
      (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, φ v ≤ 0) ∧ φ ≠ 0 := by
  exact
    winnerRegionRealHatC_sub_separating_of_nonimposing (f := f) (k := k) (cand := cand)
      (W1 := W1) (W2 := W2) (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu)
      (hbc := hbc) (hwf := hwf) (hnon := hnon) (hW1 := hW1) (hW2 := hW2) (hneq := hneq)

lemma mem_interior_halfspace_pos (cand : Finset C)
    (φ : StrongDual ℝ (ballotSubmodule cand)) (hφ : φ ≠ 0)
    {x : ballotSubmodule cand} (hx : x ∈ interior {v : ballotSubmodule cand | 0 ≤ φ v}) :
    0 < φ x := by
  have hxle : 0 ≤ φ x := by
    have hx' : x ∈ {v : ballotSubmodule cand | 0 ≤ φ v} := interior_subset hx
    simpa using hx'
  by_contra hpos
  have hx0 : φ x = 0 := le_antisymm (le_of_not_gt hpos) hxle
  have hex : ∃ w : ballotSubmodule cand, φ w ≠ 0 := by
    by_contra h
    apply hφ
    ext w
    have : φ w = 0 := by
      by_contra hw
      exact h ⟨w, hw⟩
    simpa using this
  rcases hex with ⟨w, hwne⟩
  have hwneg : ∃ wneg : ballotSubmodule cand, φ wneg < 0 := by
    by_cases hposw : 0 < φ w
    · refine ⟨-w, ?_⟩
      have : φ (-w) = -φ w := by simp
      linarith
    · have hle : φ w ≤ 0 := le_of_not_gt hposw
      have hlt : φ w < 0 := lt_of_le_of_ne hle hwne
      exact ⟨w, hlt⟩
  rcases hwneg with ⟨wneg, hwneg⟩
  have hVnhds :
      (fun t : ℝ => x + t • wneg) ⁻¹' interior {v : ballotSubmodule cand | 0 ≤ φ v} ∈
        nhds (0 : ℝ) := by
    have hcont : Continuous fun t : ℝ => x + t • wneg := by
      simpa using (continuous_const.add (continuous_id.smul continuous_const))
    have hVopen :
        IsOpen
          ((fun t : ℝ => x + t • wneg) ⁻¹' interior {v : ballotSubmodule cand | 0 ≤ φ v}) :=
      isOpen_interior.preimage hcont
    have hVmem :
        (0 : ℝ) ∈
          (fun t : ℝ => x + t • wneg) ⁻¹' interior {v : ballotSubmodule cand | 0 ≤ φ v} := by
      simpa [hx]
    exact IsOpen.mem_nhds hVopen hVmem
  rcases Metric.mem_nhds_iff.mp hVnhds with ⟨ε, hεpos, hball⟩
  rcases exists_between hεpos with ⟨r, hrpos, hrlt⟩
  have hrpos' : 0 < (r : ℝ) := hrpos
  have hrmem : (r : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    have hnonneg : (0 : ℝ) ≤ (r : ℝ) := le_of_lt hrpos'
    have hrltε_norm : ‖(r : ℝ)‖ < ε := by
      calc
        ‖(r : ℝ)‖ = |(r : ℝ)| := Real.norm_eq_abs _
        _ = (r : ℝ) := abs_of_nonneg hnonneg
        _ < ε := hrlt
    have hdist : dist (r : ℝ) 0 < ε := by
      simpa [dist_eq_norm] using hrltε_norm
    simpa [Metric.mem_ball] using hdist
  have hxmem :
      x + (r : ℝ) • wneg ∈ interior {v : ballotSubmodule cand | 0 ≤ φ v} :=
    hball hrmem
  have hxmem' : x + (r : ℝ) • wneg ∈ {v : ballotSubmodule cand | 0 ≤ φ v} :=
    interior_subset hxmem
  have hφcalc :
      φ (x + (r : ℝ) • wneg) = (r : ℝ) * φ wneg := by
    simp [hx0]
  have hφneg : φ (x + (r : ℝ) • wneg) < 0 := by
    have : (r : ℝ) * φ wneg < 0 := by
      exact mul_neg_of_pos_of_neg hrpos' hwneg
    simpa [hφcalc] using this
  exact (not_le_of_gt hφneg) (by simpa using hxmem')

noncomputable def permuteVectorR_sub_linear (cand : Finset C) (τ : Equiv.Perm C)
    (hCand : cand.image τ = cand) :
    ballotSubmodule cand →ₗ[ℝ] ballotSubmodule cand where
  toFun v :=
    ⟨permuteVectorR τ (v : VectorR C), by
      have h := IsBallotVector.permuteR (cand := cand) (τ := τ)
        (v := (v : VectorR C)) v.property
      simpa [hCand] using h⟩
  map_add' := by
    intro v w
    ext A
    simp [permuteVectorR]
  map_smul' := by
    intro r v
    ext A
    simp [permuteVectorR]

noncomputable def permuteStrongDual (cand : Finset C) (τ : Equiv.Perm C)
    (hCand : cand.image τ = cand) (φ : StrongDual ℝ (ballotSubmodule cand)) :
    StrongDual ℝ (ballotSubmodule cand) := by
  classical
  have hCand' : cand.image τ.symm = cand := by
    have h := congrArg (Finset.image τ.symm) hCand
    simpa [Finset.image_image, Function.comp] using h.symm
  exact
    φ.comp ((permuteVectorR_sub_linear (cand := cand) (τ := τ.symm) hCand').toContinuousLinearMap)

lemma jointEasySymmetry (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W1 W2 W1' W2' : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (τ : Equiv.Perm C) (hCand : cand.image τ = cand)
    (hτW1 : permuteCommittee τ W1 = W1') (hτW2 : permuteCommittee τ W2 = W2')
    (u : StrongDual ℝ (ballotSubmodule cand))
    (hu1 : ∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ u v)
    (hu2 : ∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, u v ≤ 0) :
    (∀ v ∈ winnerRegionRealHatC_sub f cand W1' hne,
        0 ≤ permuteStrongDual cand τ hCand u v) ∧
      (∀ v ∈ winnerRegionRealHatC_sub f cand W2' hne,
        permuteStrongDual cand τ hCand u v ≤ 0) := by
  classical
  have hCand' : cand.image τ.symm = cand := by
    have h := congrArg (Finset.image τ.symm) hCand
    simpa [Finset.image_image, Function.comp] using h.symm
  have hτW1' : permuteCommittee τ.symm W1' = W1 := by
    have h := permuteCommittee_symm (τ := τ.symm) (W := W1)
    simpa [hτW1] using h
  have hτW2' : permuteCommittee τ.symm W2' = W2 := by
    have h := permuteCommittee_symm (τ := τ.symm) (W := W2)
    simpa [hτW2] using h
  constructor
  · intro v hv
    have hv' : (v : VectorR C) ∈ winnerRegionRealHatC f cand W1' hne := by
      simpa [winnerRegionRealHatC_sub] using hv
    have hv'' :
        permuteVectorR τ.symm (v : VectorR C) ∈ winnerRegionRealHatC f cand W1 hne := by
      have hv'' :=
        winnerRegionRealHatC_neutral_fix (f := f) (k := k) (cand := cand) (W := W1')
          (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
          (τ := τ.symm) (hCand := hCand') (hwf := hwf) (v := (v : VectorR C)) hv'
      simpa [hτW1'] using hv''
    have hv''' :
        permuteVectorR_sub_linear (cand := cand) (τ := τ.symm) hCand' v ∈
          winnerRegionRealHatC_sub f cand W1 hne := by
      simpa [winnerRegionRealHatC_sub] using hv''
    simpa [permuteStrongDual] using hu1 _ hv'''
  · intro v hv
    have hv' : (v : VectorR C) ∈ winnerRegionRealHatC f cand W2' hne := by
      simpa [winnerRegionRealHatC_sub] using hv
    have hv'' :
        permuteVectorR τ.symm (v : VectorR C) ∈ winnerRegionRealHatC f cand W2 hne := by
      have hv'' :=
        winnerRegionRealHatC_neutral_fix (f := f) (k := k) (cand := cand) (W := W2')
          (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
          (τ := τ.symm) (hCand := hCand') (hwf := hwf) (v := (v : VectorR C)) hv'
      simpa [hτW2'] using hv''
    have hv''' :
        permuteVectorR_sub_linear (cand := cand) (τ := τ.symm) hCand' v ∈
          winnerRegionRealHatC_sub f cand W2 hne := by
      simpa [winnerRegionRealHatC_sub] using hv''
    simpa [permuteStrongDual] using hu2 _ hv'''

lemma jointPolyhedron (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hsep :
      ∀ W1 W2 : Finset C, W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k → W1 ≠ W2 →
        (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ u W1 W2 v) ∧
          (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, u W1 W2 v ≤ 0) ∧ u W1 W2 ≠ 0) :
    ∀ W1 ∈ CommitteesC cand k,
      winnerRegionRealHatC_sub f cand W1 hne =
        {v : ballotSubmodule cand |
          ∀ W2 ∈ CommitteesC cand k, W2 ≠ W1 → 0 ≤ u W1 W2 v} := by
  classical
  intro W1 hW1
  set S : Set (ballotSubmodule cand) :=
    {v | ∀ W2 ∈ CommitteesC cand k, W2 ≠ W1 → 0 ≤ u W1 W2 v}
  have hsubset : winnerRegionRealHatC_sub f cand W1 hne ⊆ S := by
    intro v hv
    intro W2 hW2 hneq
    exact (hsep W1 W2 hW1 hW2 hneq.symm).1 v hv
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    intro W2 hW2 hneq
    have hx' := hx W2 hW2 hneq
    have hy' := hy W2 hW2 hneq
    have hcalc :
        u W1 W2 (a • x + b • y) = a * u W1 W2 x + b * u W1 W2 y := by
      simp
    have : 0 ≤ a * u W1 W2 x + b * u W1 W2 y := by
      nlinarith
    simpa [hcalc] using this
  have hclosed : IsClosed S := by
    have hclosed_half : ∀ W2, IsClosed {v : ballotSubmodule cand | 0 ≤ u W1 W2 v} := by
      intro W2
      have hclosed' : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
      have hpre : IsClosed (u W1 W2 ⁻¹' Set.Ici (0 : ℝ)) :=
        IsClosed.preimage (u W1 W2).continuous hclosed'
      simpa [Set.preimage] using hpre
    have hclosed' :
        IsClosed (⋂ (W2 : Finset C) (hW2 : W2 ∈ CommitteesC cand k) (hneq : W2 ≠ W1),
          {v : ballotSubmodule cand | 0 ≤ u W1 W2 v}) := by
      refine isClosed_iInter ?_
      intro W2
      refine isClosed_iInter ?_
      intro hW2
      refine isClosed_iInter ?_
      intro hneq
      exact hclosed_half W2
    have hS :
        S =
          ⋂ (W2 : Finset C) (hW2 : W2 ∈ CommitteesC cand k) (hneq : W2 ≠ W1),
            {v : ballotSubmodule cand | 0 ≤ u W1 W2 v} := by
      ext v
      simp [S]
    simpa [hS] using hclosed'
  have hinter_nonempty :
      (interior S).Nonempty := by
    have hneW1 :=
      winnerRegionRealHatC_sub_interior_nonempty (f := f) (k := k) (cand := cand) (W := W1)
        (hne := hne) (hwf := hwf) (hanon := hanon) (hcons := hcons) (hneu := hneu)
        (hbc := hbc) hW1
    have hmono : interior (winnerRegionRealHatC_sub f cand W1 hne) ⊆ interior S :=
      interior_mono hsubset
    rcases hneW1 with ⟨x, hx⟩
    exact ⟨x, hmono hx⟩
  have hinter_subset :
      interior S ⊆ winnerRegionRealHatC_sub f cand W1 hne := by
    intro v hv
    have hvunion :
        v ∈ ⋃ W ∈ CommitteesC cand k, winnerRegionRealHatC_sub f cand W hne := by
      have : v ∈ (Set.univ : Set (ballotSubmodule cand)) := by simp
      simpa [winnerRegionRealHatC_sub_union_univ (f := f) (k := k) (cand := cand) (hne := hne)
        (hwf := hwf)] using this
    rcases Set.mem_iUnion.mp hvunion with ⟨W2, hvunion⟩
    rcases Set.mem_iUnion.mp hvunion with ⟨hW2, hvW2⟩
    by_cases hW2eq : W2 = W1
    · simpa [hW2eq] using hvW2
    · have hneq' : W1 ≠ W2 := by
        intro h
        exact hW2eq h.symm
      have hvhalf :
          v ∈ interior {v : ballotSubmodule cand | 0 ≤ u W1 W2 v} := by
        have hmono :
            interior S ⊆ interior {v : ballotSubmodule cand | 0 ≤ u W1 W2 v} := by
          refine interior_mono ?_
          intro v hv'
          exact hv' W2 hW2 hW2eq
        exact hmono hv
      have hvpos : 0 < u W1 W2 v := by
        exact mem_interior_halfspace_pos (cand := cand) (φ := u W1 W2)
          (hφ := (hsep W1 W2 hW1 hW2 hneq').2.2) hvhalf
      have hvle : u W1 W2 v ≤ 0 :=
        (hsep W1 W2 hW1 hW2 hneq').2.1 v hvW2
      exact (not_lt_of_ge hvle hvpos).elim
  have hclosure :
      closure (interior S) ⊆ winnerRegionRealHatC_sub f cand W1 hne :=
    closure_minimal hinter_subset
      (winnerRegionRealHatC_sub_closed (f := f) (cand := cand) (W := W1) (hne := hne))
  have hclosure_eq : closure (interior S) = S := by
    have h :=
      Convex.closure_interior_eq_closure_of_nonempty_interior (s := S) hconv hinter_nonempty
    simpa [IsClosed.closure_eq hclosed] using h
  have hsubset' : S ⊆ winnerRegionRealHatC_sub f cand W1 hne := by
    intro v hv
    have : v ∈ closure (interior S) := by
      simpa [hclosure_eq] using hv
    exact hclosure this
  ext v
  constructor
  · intro hv
    exact hsubset hv
  · intro hv
    exact hsubset' hv

end DongLederer
