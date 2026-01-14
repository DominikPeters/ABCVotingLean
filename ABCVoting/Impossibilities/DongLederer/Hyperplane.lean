import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic

import ABCVoting.Impossibilities.DongLederer.Convexity
import ABCVoting.Impossibilities.DongLederer.Domain

namespace DongLederer

open Profile
open scoped Pointwise

variable {C : Type*} [DecidableEq C]

abbrev VectorR (C : Type*) := Finset C → ℝ

def toRealVector (v : Vector C) : VectorR C :=
  fun A => (v A : ℝ)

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

def winnerConeC (f : Rule ℕ C) (cand : Finset C) (W : Finset C) :
    PointedCone ℝ (VectorR C) :=
  PointedCone.span ℝ (toRealVector '' winnerRegionRatC f cand W)

def winnerConeHatC (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) : PointedCone ℝ (VectorR C) :=
  PointedCone.span ℝ (toRealVector '' winnerRegionHatC f cand W hne)

def winnerRegionRealC (f : Rule ℕ C) (cand : Finset C) (W : Finset C) :
    Set (VectorR C) :=
  (winnerConeC f cand W).closure

def winnerRegionRealHatC (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) : Set (VectorR C) :=
  (winnerConeHatC f cand W hne).closure

lemma winnerRegionRealC_closed (f : Rule ℕ C) (cand : Finset C) (W : Finset C) :
    IsClosed (winnerRegionRealC f cand W) := by
  simpa [winnerRegionRealC] using
    (isClosed_closure : IsClosed (closure ((winnerConeC f cand W : Set (VectorR C)))))

lemma winnerRegionRealC_convex (f : Rule ℕ C) (cand : Finset C) (W : Finset C) :
    Convex ℝ (winnerRegionRealC f cand W) := by
  simpa [winnerRegionRealC] using
    (PointedCone.convex (C := (winnerConeC f cand W).closure))

lemma winnerRegionRealC_zero_mem (f : Rule ℕ C) (cand : Finset C) (W : Finset C) :
    (0 : VectorR C) ∈ winnerRegionRealC f cand W := by
  change (0 : VectorR C) ∈ (winnerConeC f cand W).closure
  exact (winnerConeC f cand W).closure.zero_mem

lemma winnerRegionRealC_smul_mem (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    {r : ℝ} (hr : 0 ≤ r) {v : VectorR C} (hv : v ∈ winnerRegionRealC f cand W) :
    r • v ∈ winnerRegionRealC f cand W := by
  have hv' : v ∈ (winnerConeC f cand W).closure := by
    simpa [winnerRegionRealC] using hv
  have hmem := PointedCone.smul_mem (C := (winnerConeC f cand W).closure) hr hv'
  simpa [winnerRegionRealC] using hmem

lemma winnerRegionRealC_sep_point (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (x : VectorR C) (hx : x ∉ winnerRegionRealC f cand W) :
    ∃ φ : StrongDual ℝ (VectorR C),
      (∀ v ∈ winnerRegionRealC f cand W, 0 ≤ φ v) ∧ φ x < 0 := by
  classical
  have hconv : Convex ℝ (winnerRegionRealC f cand W) :=
    winnerRegionRealC_convex (f := f) (cand := cand) (W := W)
  have hclosed : IsClosed (winnerRegionRealC f cand W) :=
    winnerRegionRealC_closed (f := f) (cand := cand) (W := W)
  obtain ⟨φ, r, hxlt, hgt⟩ :=
    geometric_hahn_banach_point_closed (t := winnerRegionRealC f cand W) hconv hclosed hx
  have h0mem : (0 : VectorR C) ∈ winnerRegionRealC f cand W :=
    winnerRegionRealC_zero_mem (f := f) (cand := cand) (W := W)
  have hrneg : r < 0 := by
    have := hgt 0 h0mem
    simpa using this
  have hnonneg : ∀ v ∈ winnerRegionRealC f cand W, 0 ≤ φ v := by
    intro v hv
    by_contra hneg
    have hvneg : φ v < 0 := lt_of_not_ge hneg
    have hrpos : 0 ≤ r / (φ v) + 1 := by
      have hdivpos : 0 < r / (φ v) := by
        exact div_pos_of_neg_of_neg hrneg hvneg
      linarith
    have hsmem : (r / (φ v) + 1) • v ∈ winnerRegionRealC f cand W := by
      exact winnerRegionRealC_smul_mem (f := f) (cand := cand) (W := W) hrpos hv
    have hineq := hgt _ hsmem
    have hmul : (r / (φ v)) * φ v = r := by
      field_simp [ne_of_lt hvneg]
    have hphi :
        φ ((r / (φ v) + 1) • v) = (r / (φ v) + 1) * φ v := by
      simpa using (φ.map_smulₛₗ (r / (φ v) + 1) v)
    have hphi' : (r / (φ v) + 1) * φ v < r := by
      calc
        (r / (φ v) + 1) * φ v = (r / (φ v)) * φ v + φ v := by ring
        _ = r + φ v := by simpa [hmul]
        _ < r := by linarith
    exact (not_lt_of_ge (le_of_lt hineq)) (hphi ▸ hphi')
  refine ⟨φ, hnonneg, ?_⟩
  have hxlt' : φ x < r := hxlt
  have : r < 0 := hrneg
  linarith

lemma winnerRegionRealHatC_closed (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) :
    IsClosed (winnerRegionRealHatC f cand W hne) := by
  simpa [winnerRegionRealHatC] using
    (isClosed_closure :
      IsClosed (closure ((winnerConeHatC f cand W hne : Set (VectorR C)))))

lemma winnerRegionRealHatC_convex (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) :
    Convex ℝ (winnerRegionRealHatC f cand W hne) := by
  simpa [winnerRegionRealHatC] using
    (PointedCone.convex (C := (winnerConeHatC f cand W hne).closure))

lemma winnerRegionRealHatC_zero_mem (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) :
    (0 : VectorR C) ∈ winnerRegionRealHatC f cand W hne := by
  change (0 : VectorR C) ∈ (winnerConeHatC f cand W hne).closure
  exact (winnerConeHatC f cand W hne).closure.zero_mem

lemma winnerRegionRealHatC_smul_mem (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) {r : ℝ} (hr : 0 ≤ r)
    {v : VectorR C} (hv : v ∈ winnerRegionRealHatC f cand W hne) :
    r • v ∈ winnerRegionRealHatC f cand W hne := by
  have hv' : v ∈ (winnerConeHatC f cand W hne).closure := by
    simpa [winnerRegionRealHatC] using hv
  have hmem := PointedCone.smul_mem (C := (winnerConeHatC f cand W hne).closure) hr hv'
  simpa [winnerRegionRealHatC] using hmem

lemma winnerRegionRealHatC_sep_point (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (x : VectorR C)
    (hx : x ∉ winnerRegionRealHatC f cand W hne) :
    ∃ φ : StrongDual ℝ (VectorR C),
      (∀ v ∈ winnerRegionRealHatC f cand W hne, 0 ≤ φ v) ∧ φ x < 0 := by
  classical
  have hconv : Convex ℝ (winnerRegionRealHatC f cand W hne) :=
    winnerRegionRealHatC_convex (f := f) (cand := cand) (W := W) (hne := hne)
  have hclosed : IsClosed (winnerRegionRealHatC f cand W hne) :=
    winnerRegionRealHatC_closed (f := f) (cand := cand) (W := W) (hne := hne)
  obtain ⟨φ, r, hxlt, hgt⟩ :=
    geometric_hahn_banach_point_closed (t := winnerRegionRealHatC f cand W hne) hconv hclosed hx
  have h0mem : (0 : VectorR C) ∈ winnerRegionRealHatC f cand W hne :=
    winnerRegionRealHatC_zero_mem (f := f) (cand := cand) (W := W) (hne := hne)
  have hrneg : r < 0 := by
    have := hgt 0 h0mem
    simpa using this
  have hnonneg : ∀ v ∈ winnerRegionRealHatC f cand W hne, 0 ≤ φ v := by
    intro v hv
    by_contra hneg
    have hvneg : φ v < 0 := lt_of_not_ge hneg
    have hrpos : 0 ≤ r / (φ v) + 1 := by
      have hdivpos : 0 < r / (φ v) := by
        exact div_pos_of_neg_of_neg hrneg hvneg
      linarith
    have hsmem : (r / (φ v) + 1) • v ∈ winnerRegionRealHatC f cand W hne := by
      exact winnerRegionRealHatC_smul_mem (f := f) (cand := cand) (W := W) (hne := hne) hrpos hv
    have hineq := hgt _ hsmem
    have hmul : (r / (φ v)) * φ v = r := by
      field_simp [ne_of_lt hvneg]
    have hphi :
        φ ((r / (φ v) + 1) • v) = (r / (φ v) + 1) * φ v := by
      simpa using (φ.map_smulₛₗ (r / (φ v) + 1) v)
    have hphi' : (r / (φ v) + 1) * φ v < r := by
      calc
        (r / (φ v) + 1) * φ v = (r / (φ v)) * φ v + φ v := by ring
        _ = r + φ v := by simpa [hmul]
        _ < r := by linarith
    exact (not_lt_of_ge (le_of_lt hineq)) (hphi ▸ hphi')
  refine ⟨φ, hnonneg, ?_⟩
  have hxlt' : φ x < r := hxlt
  have : r < 0 := hrneg
  linarith

lemma mem_winnerRegionHatC (f : Rule ℕ C) (k : ℕ) (P : Profile ℕ C) (W : Finset C)
    (hW : W ∈ f P) (hbc : Rule.BallotCountInvariant f) (hanon : Rule.Anonymous f)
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
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f)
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
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f)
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

lemma winnerRegionHatC_neutral (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f)
    (hwf : Rule.WellFormed f k) (v : Vector C) (τ : Equiv.Perm C) :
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
    (hbc : Rule.BallotCountInvariant f) (hwf : Rule.WellFormed f k) :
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

lemma winnerRegionHatC_perm_iff (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f)
    (hwf : Rule.WellFormed f k) (v : Vector C) (τ : Equiv.Perm C) :
    v ∈ winnerRegionHatC f cand W hne ↔
      permuteVector τ v ∈
        winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
          (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  constructor
  · intro hv
    exact winnerRegionHatC_neutral (f := f) (k := k) (cand := cand) (W := W) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (v := v) (τ := τ) hv
  · intro hv
    have hne' := ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne
    have hne'' : (ballotSpaceC cand).Nonempty := by
      simpa [Finset.image_image, Function.comp] using
        (ballotSpaceC_nonempty_image (cand := cand.image τ) (τ := τ.symm) hne')
    have hv' :=
      winnerRegionHatC_neutral (f := f) (k := k) (cand := cand.image τ)
        (W := permuteCommittee τ W) (hne := hne') (hanon := hanon) (hcons := hcons)
        (hneu := hneu) (hbc := hbc) (hwf := hwf) (v := permuteVector τ v)
        (τ := τ.symm) hv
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

lemma winnerRegionHatC_profile_iff (f : Rule ℕ C) (k : ℕ) (P : Profile ℕ C) (W : Finset C)
    (hbc : Rule.BallotCountInvariant f) (hanon : Rule.Anonymous f)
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
  have hv' :
      toRealVector v ∈ (winnerConeHatC f cand W hne : Set (VectorR C)) := by
    have hv'' : toRealVector v ∈ toRealVector '' winnerRegionHatC f cand W hne := by
      exact ⟨v, hv, rfl⟩
    exact
      (PointedCone.subset_span (R := ℝ)
          (s := toRealVector '' winnerRegionHatC f cand W hne)) hv''
  exact subset_closure hv'

lemma winnerRegionHatC_scaled_sum_nat (f : Rule ℕ C) (k : ℕ) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f)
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
    (hbc : Rule.BallotCountInvariant f) (hanon : Rule.Anonymous f)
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
  have hEqP :=
    gHat_profileVectorRat (f := f) (k := k) (P := P) (hbc := hbc) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hwf := hwf)
  have hW' : W ∈ gHat f P.candidates (profileVectorRat P)
      (profileVectorRat_ballotSpace_zero P) (ballotSpaceC_nonempty_of_profile P) := by
    simpa [hEqP] using hW
  simpa [hEq] using hW'

lemma winnerRegionRealHatC_nonempty_of_nonimposing (f : Rule ℕ C) (k : ℕ)
    (cand W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (hnon : Rule.NonImposing f cand k) (hWsub : W ⊆ cand) (hWcard : W.card = k)
    (hbc : Rule.BallotCountInvariant f) (hanon : Rule.Anonymous f)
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

lemma IsBallotVector.toRealVector (cand : Finset C) {v : Vector C}
    (hv : IsBallotVector cand v) : IsBallotVector cand (toRealVector v) := by
  intro A hA
  have hv0 : v A = 0 := hv A hA
  change (v A : ℝ) = 0
  exact_mod_cast hv0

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

lemma winnerRegionRealHatC_sub_closed (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) :
    IsClosed (winnerRegionRealHatC_sub f cand W hne) := by
  change IsClosed
      ((fun v : ballotSubmodule cand => (v : VectorR C)) ⁻¹'
        winnerRegionRealHatC f cand W hne)
  exact isClosed_induced (winnerRegionRealHatC_closed (f := f) (cand := cand) (W := W) (hne := hne))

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
    (cand : Finset C) (hne : (ballotSpaceC cand).Nonempty) (hwf : Rule.WellFormed f k)
    [BaireSpace (ballotSubmodule cand)] :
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

lemma winnerRegionRealHatC_sub_convex (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) :
    Convex ℝ (winnerRegionRealHatC_sub f cand W hne) := by
  have hconv := winnerRegionRealHatC_convex (f := f) (cand := cand) (W := W) (hne := hne)
  simpa [winnerRegionRealHatC_sub] using
    (Convex.linear_preimage
      (f := (Submodule.subtypeL (ballotSubmodule cand)).toLinearMap) hconv)

lemma winnerRegionRealHatC_sub_smul_mem (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) {r : ℝ} (hr : 0 ≤ r)
    {v : ballotSubmodule cand} (hv : v ∈ winnerRegionRealHatC_sub f cand W hne) :
    r • v ∈ winnerRegionRealHatC_sub f cand W hne := by
  have hv' : (v : VectorR C) ∈ winnerRegionRealHatC f cand W hne := hv
  have hmem :=
    winnerRegionRealHatC_smul_mem (f := f) (cand := cand) (W := W) (hne := hne)
      (r := r) (hr := hr) (v := (v : VectorR C)) hv'
  simpa [winnerRegionRealHatC_sub] using hmem

lemma winnerRegionRealHatC_sub_smul_eq (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) {r : ℝ} (hr : 0 < r) :
    (r : ℝ) • winnerRegionRealHatC_sub f cand W hne =
      winnerRegionRealHatC_sub f cand W hne := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact winnerRegionRealHatC_sub_smul_mem (f := f) (cand := cand) (W := W) (hne := hne)
      (r := r) (hr := le_of_lt hr) hv
  · intro v hv
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr
    refine ⟨(1 / r : ℝ) • v, ?_, ?_⟩
    · have hpos : 0 ≤ (1 / r : ℝ) := by
        exact le_of_lt (one_div_pos.mpr hr)
      exact winnerRegionRealHatC_sub_smul_mem (f := f) (cand := cand) (W := W) (hne := hne)
        (r := (1 / r : ℝ)) (hr := hpos) hv
    · calc
        (r : ℝ) • ((1 / r : ℝ) • v) = (r * (1 / r : ℝ)) • v := by
          simp [smul_smul]
        _ = (1 : ℝ) • v := by
          field_simp [hrne]
        _ = v := by simp

lemma winnerRegionRealHatC_sub_interior_smul (f : Rule ℕ C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) {r : ℝ} (hr : 0 < r) :
    (r : ℝ) • interior (winnerRegionRealHatC_sub f cand W hne) =
      interior (winnerRegionRealHatC_sub f cand W hne) := by
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr
  have h := interior_smul₀ (c := (r : ℝ)) (s := winnerRegionRealHatC_sub f cand W hne) hrne
  simpa [winnerRegionRealHatC_sub_smul_eq (f := f) (cand := cand) (W := W) (hne := hne)
    (r := r) hr] using h.symm

lemma winnerRegionRealHatC_sub_separating (f : Rule ℕ C) (cand : Finset C)
    (W1 W2 : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (hdisj :
      Disjoint (interior (winnerRegionRealHatC_sub f cand W1 hne))
        (interior (winnerRegionRealHatC_sub f cand W2 hne)))
    (hne1 : (interior (winnerRegionRealHatC_sub f cand W1 hne)).Nonempty)
    (hne2 : (interior (winnerRegionRealHatC_sub f cand W2 hne)).Nonempty) :
    ∃ φ : StrongDual ℝ (ballotSubmodule cand),
      (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ φ v) ∧
      (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, φ v ≤ 0) ∧ φ ≠ 0 := by
  classical
  set S1 := winnerRegionRealHatC_sub f cand W1 hne
  set S2 := winnerRegionRealHatC_sub f cand W2 hne
  have hconv1 : Convex ℝ S1 :=
    winnerRegionRealHatC_sub_convex (f := f) (cand := cand) (W := W1) (hne := hne)
  have hconv2 : Convex ℝ S2 :=
    winnerRegionRealHatC_sub_convex (f := f) (cand := cand) (W := W2) (hne := hne)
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
        simpa [S2] using
          (winnerRegionRealHatC_sub_interior_smul (f := f) (cand := cand) (W := W2) (hne := hne)
            (r := t) htpos)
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
        simpa [S1] using
          (winnerRegionRealHatC_sub_interior_smul (f := f) (cand := cand) (W := W1) (hne := hne)
            (r := t) htpos)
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

end DongLederer
