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

end DongLederer
