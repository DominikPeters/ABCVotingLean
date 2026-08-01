import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.NhdsWithin

import ABCVoting.Characterizations.DongLederer.DomainExtension

namespace DongLederer

open Profile
open scoped Pointwise Matrix

universe u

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
  have hcoe :
      (LinearEquiv.piCongrLeft ℝ (fun _ : Finset C => ℝ) (Equiv.finsetCongr τ)) v =
        Equiv.piCongrLeft (fun _ : Finset C => ℝ) (Equiv.finsetCongr τ) v := rfl
  simpa [permuteVectorR_linear, permuteVectorR, hcoe, Equiv.finsetCongr_symm,
    Equiv.finsetCongr_apply, Finset.map_eq_image, Finset.image_image, Function.comp] using h

/--
Rational winner region via the representation-explicit `gHat` extension.

Note: this is representation-driven via explicit `RatRepExt` witnesses from
`DomainExtension.lean`.
-/
def winnerRegionHatC (f : Rule.{u} C) (cand : Finset C) (W : Finset C)
    (_hne : (ballotSpaceC cand).Nonempty) : Set (Vector C) :=
  {v | ∃ rep : RatRepExt cand v, W ∈ gRatExt f cand v rep}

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

def winnerRegionRealHatC (f : Rule.{u} C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) : Set (VectorR C) :=
  closure (toRealVector '' winnerRegionHatC f cand W hne)

lemma winnerRegionRealHatC_closed (f : Rule.{u} C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) :
    IsClosed (winnerRegionRealHatC f cand W hne) := by
  simpa [winnerRegionRealHatC] using
    (isClosed_closure :
      IsClosed (closure (toRealVector '' winnerRegionHatC f cand W hne)))

lemma mem_winnerRegionHatC (f : Rule.{u} C) {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Profile V C) (W : Finset C) (hW : W ∈ f P)
    (hbc : Rule.BallotCountInvariant f P.candidates) :
    profileVectorRat P ∈
      winnerRegionHatC f P.candidates W (ballotSpaceC_nonempty_of_profile P) := by
  classical
  let vNat : Finset C → ℕ := fun A => countBallot P A
  have hzeroNat : ∀ A, A ∉ ballotSpaceC P.candidates → vNat A = 0 := by
    intro A hA
    have hnotBallot : ¬ P.IsBallot A := by
      intro hBallot
      exact hA (mem_ballotSpaceC_iff.mpr hBallot)
    simpa [vNat] using countBallot_eq_zero_of_not_ballot (P := P) (A := A) hnotBallot
  have hposNat : ∃ A ∈ ballotSpaceC P.candidates, 0 < vNat A := by
    let v0 : V := Classical.choice (inferInstance : Nonempty V)
    refine ⟨P.approves v0, ?_, ?_⟩
    · exact mem_ballotSpaceC_iff.mpr ⟨P.approves_subset v0, P.approves_nonempty v0⟩
    · unfold vNat countBallot
      refine Finset.card_pos.mpr ?_
      refine ⟨v0, ?_⟩
      simp
  let intRep : IntRepExt P.candidates (fun A => (vNat A : ℤ)) :=
    { v := vNat
      ℓ := 0
      hzero := hzeroNat
      hpos := hposNat
      eqn := by
        funext A
        simp [vNat] }
  let ratRep : RatRepExt P.candidates (profileVectorRat P) :=
    { z := fun A => (vNat A : ℤ)
      ℓ := 1
      hℓ := by decide
      hrep := intRep
      eqn := by
        funext A
        simp [vNat, profileVectorRat] }
  have hEqNat :
      gNatExt f P.candidates vNat hzeroNat hposNat =
        gHat f P.candidates (profileVectorRat P) (RatRep.ofProfile P) := by
    exact gNatExt_eq_of_rep (f := f) (cand := P.candidates) (v := vNat)
      (hzero := hzeroNat) (hpos := hposNat) (rep := RatRep.ofProfile P) hbc
  have hWgHat : W ∈ gHat f P.candidates (profileVectorRat P) (RatRep.ofProfile P) := by
    simpa [gHat_profileVectorRat] using hW
  have hWNat : W ∈ gNatExt f P.candidates vNat hzeroNat hposNat := by
    simpa [hEqNat] using hWgHat
  have hWRat : W ∈ gRatExt f P.candidates (profileVectorRat P) ratRep := by
    simpa [gRatExt, gIntExt, ratRep, intRep, vNat] using hWNat
  exact ⟨ratRep, hWRat⟩

lemma winnerRegionHatC_add (f : Rule.{u} C) (k : ℕ) (hcons : Rule.Consistent f)
    (cand : Finset C) (W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (v1 v2 : Vector C) :
    v1 ∈ winnerRegionHatC f cand W hne →
      v2 ∈ winnerRegionHatC f cand W hne →
        v1 + v2 ∈ winnerRegionHatC f cand W hne := by
  rintro ⟨rep1, hW1⟩ ⟨rep2, hW2⟩
  have hinter :
      (gRatExt f cand v1 rep1 ∩ gRatExt f cand v2 rep2).Nonempty := by
    exact ⟨W, Finset.mem_inter.mpr ⟨hW1, hW2⟩⟩
  have hcons' :=
    gRatExt_consistent_add (f := f) (cand := cand) (k := k)
      (q1 := v1) (q2 := v2) (rep1 := rep1) (rep2 := rep2)
      (hcons := hcons) (hbc := hbc) (hwf := hwf) hinter
  have hWsum : W ∈ gRatExt f cand (v1 + v2) (RatRepExt.add cand rep1 rep2) := by
    have hWin : W ∈ gRatExt f cand v1 rep1 ∩ gRatExt f cand v2 rep2 := by
      exact Finset.mem_inter.mpr ⟨hW1, hW2⟩
    simpa [hcons'] using hWin
  exact ⟨RatRepExt.add cand rep1 rep2, hWsum⟩

lemma winnerRegionHatC_neutral (f : Rule.{u} C) (hneu : Rule.Neutral f)
    (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (τ : Equiv.Perm C) (v : Vector C)
    (hbc : Rule.BallotCountInvariant f cand) :
    v ∈ winnerRegionHatC f cand W hne →
      permuteVector τ v ∈
        winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
          (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  rintro ⟨rep, hW⟩
  have hEq :=
    gRatExt_neutral (f := f) (cand := cand) (q := v) (rep := rep)
      (τ := τ) (hneu := hneu) (hbc := hbc)
  have hW' :
      permuteCommittee τ W ∈
        gRatExt f (cand.image τ) (permuteVector τ v) (RatRepExt.permute cand τ rep) := by
    have hmem : permuteCommittee τ W ∈ permuteCommittees τ (gRatExt f cand v rep) :=
      Finset.mem_image_of_mem _ hW
    simpa [hEq] using hmem
  exact ⟨RatRepExt.permute cand τ rep, hW'⟩

lemma winnerRegionHatC_eq_of_hne (f : Rule.{u} C) (cand W : Finset C)
    (hne1 hne2 : (ballotSpaceC cand).Nonempty) :
    winnerRegionHatC f cand W hne1 = winnerRegionHatC f cand W hne2 := by
  rfl

lemma winnerRegionHatC_congr_cand (f : Rule.{u} C) (cand1 cand2 W : Finset C)
    (hCand : cand1 = cand2) (hne1 : (ballotSpaceC cand1).Nonempty)
    (hne2 : (ballotSpaceC cand2).Nonempty) :
    winnerRegionHatC f cand1 W hne1 = winnerRegionHatC f cand2 W hne2 := by
  cases hCand
  exact winnerRegionHatC_eq_of_hne (f := f) (cand := cand1) (W := W)
    (hne1 := hne1) (hne2 := hne2)

lemma winnerRegionRealHatC_eq_of_hne (f : Rule.{u} C) (cand W : Finset C)
    (hne1 hne2 : (ballotSpaceC cand).Nonempty) :
    winnerRegionRealHatC f cand W hne1 = winnerRegionRealHatC f cand W hne2 := by
  simp [winnerRegionRealHatC, winnerRegionHatC_eq_of_hne (f := f) (cand := cand) (W := W)
    (hne1 := hne1) (hne2 := hne2)]

lemma winnerRegionRealHatC_congr_cand (f : Rule.{u} C) (cand1 cand2 W : Finset C)
    (hCand : cand1 = cand2) (hne1 : (ballotSpaceC cand1).Nonempty)
    (hne2 : (ballotSpaceC cand2).Nonempty) :
    winnerRegionRealHatC f cand1 W hne1 = winnerRegionRealHatC f cand2 W hne2 := by
  cases hCand
  exact winnerRegionRealHatC_eq_of_hne (f := f) (cand := cand1) (W := W)
    (hne1 := hne1) (hne2 := hne2)

lemma permuteVector_symm (τ : Equiv.Perm C) (v : Vector C) :
    permuteVector τ.symm (permuteVector τ v) = v := by
  funext A
  simp [permuteVector, Finset.image_image]

lemma winnerRegionHatC_perm_iff (f : Rule.{u} C) (hneu : Rule.Neutral f)
    (cand : Finset C) (W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (τ : Equiv.Perm C) (v : Vector C) (hbc : Rule.BallotCountInvariant f cand) :
    v ∈ winnerRegionHatC f cand W hne ↔
      permuteVector τ v ∈
        winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
          (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  constructor
  · intro hv
    exact winnerRegionHatC_neutral (f := f) (hneu := hneu) (cand := cand)
      (W := W) (hne := hne) (τ := τ) (v := v) (hbc := hbc) hv
  · intro hv
    have hne' :
        (ballotSpaceC (cand.image τ)).Nonempty :=
      ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne
    have hbc' : Rule.BallotCountInvariant f (cand.image τ) :=
      Rule.BallotCountInvariant.image (f := f) (cand := cand) (τ := τ) hbc hneu
    have hne'' : (ballotSpaceC cand).Nonempty := by
      simpa [Finset.image_image, Function.comp] using
        (ballotSpaceC_nonempty_image (cand := cand.image τ) (τ := τ.symm) hne')
    have hne''' : (ballotSpaceC ((cand.image τ).image τ.symm)).Nonempty := by
      simpa [Finset.image_image, Function.comp] using
        (ballotSpaceC_nonempty_image (cand := cand.image τ) (τ := τ.symm) hne')
    have hCand' : (cand.image τ).image τ.symm = cand := by
      simpa [Finset.image_image, Function.comp]
    have hW' : permuteCommittee τ.symm (permuteCommittee τ W) = W := by
      simpa [permuteCommittee] using (permuteCommittee_symm (τ := τ.symm) (W := W))
    have hv' :=
      winnerRegionHatC_neutral (f := f) (hneu := hneu) (cand := cand.image τ)
        (W := permuteCommittee τ W) (hne := hne') (τ := τ.symm)
        (v := permuteVector τ v) (hbc := hbc') hv
    have hv'' :
        permuteVector τ.symm (permuteVector τ v) ∈
          winnerRegionHatC f ((cand.image τ).image τ.symm) W hne''' := by
      simpa [hW'] using hv'
    have hCandEq := winnerRegionHatC_congr_cand (f := f)
      (cand1 := (cand.image τ).image τ.symm) (cand2 := cand) (W := W)
      (hCand := hCand') (hne1 := hne''') (hne2 := hne'')
    have hv''' :
        permuteVector τ.symm (permuteVector τ v) ∈ winnerRegionHatC f cand W hne'' := by
      exact hCandEq ▸ hv''
    have hEq := winnerRegionHatC_eq_of_hne (f := f) (cand := cand) (W := W)
      (hne1 := hne'') (hne2 := hne)
    have hv'''' : v ∈ winnerRegionHatC f cand W hne'' := by
      simpa [permuteVector_symm] using hv'''
    exact hEq ▸ hv''''

lemma winnerRegionHatC_image (f : Rule.{u} C) (hneu : Rule.Neutral f)
    (cand : Finset C) (W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (τ : Equiv.Perm C) (hbc : Rule.BallotCountInvariant f cand) :
    permuteVector τ '' winnerRegionHatC f cand W hne =
      winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
        (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  ext v
  constructor
  · rintro ⟨v0, hv0, rfl⟩
    exact (winnerRegionHatC_perm_iff (f := f) (hneu := hneu) (cand := cand) (W := W)
      (hne := hne) (τ := τ) (v := v0) (hbc := hbc)).1 hv0
  · intro hv
    have hpermvv : permuteVector τ (permuteVector τ.symm v) = v := by
      simpa using (permuteVector_symm (τ := τ.symm) (v := v))
    have hvperm :
        permuteVector τ (permuteVector τ.symm v) ∈
          winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
            (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
      simpa [hpermvv] using hv
    have hv' :=
      (winnerRegionHatC_perm_iff (f := f) (hneu := hneu) (cand := cand) (W := W)
        (hne := hne) (τ := τ) (v := permuteVector τ.symm v) (hbc := hbc)).2 hvperm
    refine ⟨permuteVector τ.symm v, ?_, ?_⟩
    · simpa using hv'
    · simpa [hpermvv]

lemma winnerRegionHatC_toReal_image (f : Rule.{u} C) (hneu : Rule.Neutral f)
    (cand : Finset C) (W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (τ : Equiv.Perm C) (hbc : Rule.BallotCountInvariant f cand) :
    permuteVectorR τ '' (toRealVector '' winnerRegionHatC f cand W hne) =
      toRealVector '' winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
        (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  ext x
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨permuteVector τ v, ?_, ?_⟩
    · exact (winnerRegionHatC_perm_iff (f := f) (hneu := hneu) (cand := cand) (W := W)
        (hne := hne) (τ := τ) (v := v) (hbc := hbc)).1 hv
    · simp [permuteVectorR_toRealVector]
  · rintro ⟨v, hv, rfl⟩
    have hpermvv : permuteVector τ (permuteVector τ.symm v) = v := by
      simpa using (permuteVector_symm (τ := τ.symm) (v := v))
    refine ⟨toRealVector (permuteVector τ.symm v), ?_, ?_⟩
    · refine ⟨permuteVector τ.symm v, ?_, rfl⟩
      have hvperm :
          permuteVector τ (permuteVector τ.symm v) ∈
            winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
              (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
        simpa [hpermvv] using hv
      exact (winnerRegionHatC_perm_iff (f := f) (hneu := hneu) (cand := cand) (W := W)
        (hne := hne) (τ := τ) (v := permuteVector τ.symm v) (hbc := hbc)).2 hvperm
    · have h := congrArg toRealVector (permuteVector_symm (τ := τ.symm) (v := v))
      simpa [permuteVectorR_toRealVector] using h

lemma winnerRegionRealHatC_image (f : Rule.{u} C) (hneu : Rule.Neutral f)
    (cand : Finset C) (W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (τ : Equiv.Perm C) (hbc : Rule.BallotCountInvariant f cand) :
    permuteVectorR τ '' winnerRegionRealHatC f cand W hne =
      winnerRegionRealHatC f (cand.image τ) (permuteCommittee τ W)
        (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  classical
  calc
    permuteVectorR τ '' winnerRegionRealHatC f cand W hne =
        permuteVectorR τ '' closure (toRealVector '' winnerRegionHatC f cand W hne) := by
          rfl
    _ = closure (permuteVectorR τ '' (toRealVector '' winnerRegionHatC f cand W hne)) := by
          simpa [permuteVectorR_homeomorph_apply] using
            (Homeomorph.image_closure (permuteVectorR_homeomorph (C := C) τ)
              (toRealVector '' winnerRegionHatC f cand W hne))
    _ = closure
        (toRealVector '' winnerRegionHatC f (cand.image τ) (permuteCommittee τ W)
          (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne)) := by
          simpa [winnerRegionHatC_toReal_image (f := f) (hneu := hneu) (cand := cand)
            (W := W) (hne := hne) (τ := τ) (hbc := hbc)]
    _ = winnerRegionRealHatC f (cand.image τ) (permuteCommittee τ W)
          (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
          rfl

lemma winnerRegionRealHatC_neutral (f : Rule.{u} C) (hneu : Rule.Neutral f)
    (cand : Finset C) (W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (τ : Equiv.Perm C) (v : VectorR C) (hbc : Rule.BallotCountInvariant f cand) :
    v ∈ winnerRegionRealHatC f cand W hne →
      permuteVectorR τ v ∈
        winnerRegionRealHatC f (cand.image τ) (permuteCommittee τ W)
          (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) := by
  intro hv
  have hmem :
      permuteVectorR τ v ∈ permuteVectorR τ '' winnerRegionRealHatC f cand W hne :=
    ⟨v, hv, rfl⟩
  simpa [winnerRegionRealHatC_image (f := f) (hneu := hneu) (cand := cand)
    (W := W) (hne := hne) (τ := τ) (hbc := hbc)] using hmem

lemma winnerRegionRealHatC_neutral_fix (f : Rule.{u} C) (hneu : Rule.Neutral f)
    (cand : Finset C) (W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (τ : Equiv.Perm C) (hCand : cand.image τ = cand) (v : VectorR C)
    (hbc : Rule.BallotCountInvariant f cand) :
    v ∈ winnerRegionRealHatC f cand W hne →
      permuteVectorR τ v ∈ winnerRegionRealHatC f cand (permuteCommittee τ W) hne := by
  intro hv
  have hv' :=
    winnerRegionRealHatC_neutral (f := f) (hneu := hneu) (cand := cand) (W := W)
      (hne := hne) (τ := τ) (v := v) (hbc := hbc) hv
  have hne' : (ballotSpaceC (cand.image τ)).Nonempty :=
    ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne
  have hEq :=
    winnerRegionRealHatC_congr_cand (f := f) (cand1 := cand.image τ) (cand2 := cand)
      (W := permuteCommittee τ W) (hCand := hCand) (hne1 := hne') (hne2 := hne)
  simpa [hEq] using hv'

lemma winnerRegionHatC_profile_iff (f : Rule.{u} C) (k : ℕ)
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Profile V C) (W : Finset C)
    (hbc : Rule.BallotCountInvariant f P.candidates)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f) (hwf : Rule.WellFormed f k) :
    profileVectorRat P ∈
        winnerRegionHatC f P.candidates W (ballotSpaceC_nonempty_of_profile P) ↔
      W ∈ f P := by
  classical
  constructor
  · rintro ⟨rep, hWrep⟩
    let vNat : Finset C → ℕ := fun A => countBallot P A
    have hzeroNat : ∀ A, A ∉ ballotSpaceC P.candidates → vNat A = 0 := by
      intro A hA
      have hnotBallot : ¬ P.IsBallot A := by
        intro hBallot
        exact hA (mem_ballotSpaceC_iff.mpr hBallot)
      simpa [vNat] using countBallot_eq_zero_of_not_ballot (P := P) (A := A) hnotBallot
    have hposNat : ∃ A ∈ ballotSpaceC P.candidates, 0 < vNat A := by
      let v0 : V := Classical.choice (inferInstance : Nonempty V)
      refine ⟨P.approves v0, ?_, ?_⟩
      · exact mem_ballotSpaceC_iff.mpr ⟨P.approves_subset v0, P.approves_nonempty v0⟩
      · unfold vNat countBallot
        refine Finset.card_pos.mpr ?_
        refine ⟨v0, ?_⟩
        simp
    let intRep : IntRepExt P.candidates (fun A => (vNat A : ℤ)) :=
      { v := vNat
        ℓ := 0
        hzero := hzeroNat
        hpos := hposNat
        eqn := by
          funext A
          simp [vNat] }
    let ratRep : RatRepExt P.candidates (profileVectorRat P) :=
      { z := fun A => (vNat A : ℤ)
        ℓ := 1
        hℓ := by decide
        hrep := intRep
        eqn := by
          funext A
          simp [vNat, profileVectorRat] }
    have hEqRep :
        gRatExt f P.candidates (profileVectorRat P) rep =
          gRatExt f P.candidates (profileVectorRat P) ratRep :=
      gRatExt_eq_of_rep_full (f := f) (cand := P.candidates) (k := k) (q := profileVectorRat P)
        (rep1 := rep) (rep2 := ratRep) (hne := ballotSpaceC_nonempty_of_profile P)
        (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
    have hWrat : W ∈ gRatExt f P.candidates (profileVectorRat P) ratRep := by
      simpa [hEqRep] using hWrep
    have hWNat : W ∈ gNatExt f P.candidates vNat hzeroNat hposNat := by
      simpa [gRatExt, gIntExt, ratRep, intRep, vNat] using hWrat
    have hEqNat :
        gNatExt f P.candidates vNat hzeroNat hposNat =
          gHat f P.candidates (profileVectorRat P) (RatRep.ofProfile P) := by
      exact gNatExt_eq_of_rep (f := f) (cand := P.candidates) (v := vNat)
        (hzero := hzeroNat) (hpos := hposNat) (rep := RatRep.ofProfile P) hbc
    have hWgHat : W ∈ gHat f P.candidates (profileVectorRat P) (RatRep.ofProfile P) := by
      simpa [hEqNat] using hWNat
    simpa [gHat_profileVectorRat] using hWgHat
  · intro hW
    exact mem_winnerRegionHatC (f := f) (P := P) (W := W) hW hbc

lemma winnerRegionHatC_toReal_mem (f : Rule.{u} C) (cand : Finset C) (W : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (v : Vector C)
    (hv : v ∈ winnerRegionHatC f cand W hne) :
    toRealVector v ∈ winnerRegionRealHatC f cand W hne := by
  exact subset_closure ⟨v, hv, rfl⟩

lemma winnerRegionHatC_nonempty_of_nonimposing (f : Rule.{u} C) (k : ℕ)
    (cand W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (hnon : Rule.NonImposing f cand k) (hWsub : W ⊆ cand) (hWcard : W.card = k)
    (hbc : Rule.BallotCountInvariant f cand) :
    (winnerRegionHatC f cand W hne).Nonempty := by
  obtain ⟨V, _, _, _, P, hPcand, hP⟩ := hnon W hWsub hWcard
  have hW : W ∈ f P := by
    simpa [hP] using (Finset.mem_singleton_self W)
  subst hPcand
  have hbcP : Rule.BallotCountInvariant f P.candidates := hbc
  refine ⟨profileVectorRat P, ?_⟩
  exact mem_winnerRegionHatC (f := f) (P := P) (W := W) hW hbcP

lemma winnerRegionRealHatC_nonempty_of_nonimposing (f : Rule.{u} C) (k : ℕ)
    (cand W : Finset C) (hne : (ballotSpaceC cand).Nonempty)
    (hnon : Rule.NonImposing f cand k) (hWsub : W ⊆ cand) (hWcard : W.card = k)
    (hbc : Rule.BallotCountInvariant f cand) :
    (winnerRegionRealHatC f cand W hne).Nonempty := by
  rcases winnerRegionHatC_nonempty_of_nonimposing (f := f) (k := k) (cand := cand) (W := W)
      (hne := hne) (hnon := hnon) (hWsub := hWsub) (hWcard := hWcard)
      (hbc := hbc) with ⟨v, hv⟩
  refine ⟨toRealVector v, ?_⟩
  exact winnerRegionHatC_toReal_mem (f := f) (cand := cand) (W := W) (hne := hne) (v := v) hv

end DongLederer
