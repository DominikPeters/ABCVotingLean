import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Group.End

import ABCVoting.Characterizations.DongLederer.Axioms
import ABCVoting.Characterizations.DongLederer.Vectors

namespace DongLederer

open Finset Profile

universe u

variable {C : Type*} [DecidableEq C]

abbrev Vector (C : Type*) [DecidableEq C] := Finset C → ℚ

def permuteVector (τ : Equiv.Perm C) (v : Vector C) : Vector C :=
  fun A => v (A.image τ.symm)

lemma permuteVector_profileVectorRat {V : Type u} [Fintype V] [DecidableEq V]
    (τ : Equiv.Perm C) (P : Profile V C) :
    profileVectorRat (Profile.permuteCandidates τ P) =
      permuteVector τ (profileVectorRat P) := by
  funext A
  simp [permuteVector, profileVectorRat_permuteCandidates]

/-- Nonempty ballots over a fixed candidate set. -/
def ballotSpaceC (cand : Finset C) : Finset (Finset C) :=
  cand.powerset.erase ∅

/-- Vectors supported on `ballotSpaceC cand`. -/
def IsBallotVector (cand : Finset C) {α : Type*} [Zero α] (v : Finset C → α) : Prop :=
  ∀ A, A ∉ ballotSpaceC cand → v A = 0

lemma mem_ballotSpaceC_iff {cand A : Finset C} :
    A ∈ ballotSpaceC cand ↔ A ⊆ cand ∧ A.Nonempty := by
  classical
  unfold ballotSpaceC
  constructor
  · intro hA
    have hA' : A ∈ cand.powerset := (Finset.mem_erase.mp hA).2
    have hsubset : A ⊆ cand := Finset.mem_powerset.mp hA'
    have hne : A.Nonempty := by
      have hne' : A ≠ ∅ := (Finset.mem_erase.mp hA).1
      exact Finset.nonempty_iff_ne_empty.mpr hne'
    exact ⟨hsubset, hne⟩
  · rintro ⟨hsubset, hne⟩
    refine Finset.mem_erase.mpr ?_
    refine ⟨Finset.nonempty_iff_ne_empty.mp hne, Finset.mem_powerset.mpr hsubset⟩

lemma card_subtype_cand (cand W : Finset C) (hW : W ⊆ cand) :
    Fintype.card {x : {y // y ∈ cand} // (x : C) ∈ W} = W.card := by
  classical
  have hcongr :
      Fintype.card {x : {y // y ∈ cand} // (x : C) ∈ W} =
        Fintype.card {x : C // x ∈ W} := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun x => ⟨x.1.1, x.2⟩
        , invFun := fun x => ⟨⟨x.1, hW x.2⟩, x.2⟩
        , left_inv := ?_, right_inv := ?_ }
    · intro x
      cases x with
      | mk x hx =>
        cases x with
        | mk x hxCand =>
          rfl
    · intro x
      rfl
  have hcard : Fintype.card {x : C // x ∈ W} = W.card := by
    simp
  simpa [hcongr] using hcard

lemma exists_perm_map_committee (cand W1 W2 : Finset C) (hW1 : W1 ⊆ cand)
    (hW2 : W2 ⊆ cand) (hcard : W1.card = W2.card) :
    ∃ τ : Equiv.Perm C, permuteCommittee τ W1 = W2 ∧ cand.image τ = cand := by
  classical
  let α := {x : C // x ∈ cand}
  have hcard' :
      Fintype.card {x : α // (x : C) ∈ W1} =
        Fintype.card {x : α // (x : C) ∈ W2} := by
    calc
      Fintype.card {x : α // (x : C) ∈ W1} = W1.card := by
        simpa [α] using card_subtype_cand cand W1 hW1
      _ = W2.card := hcard
      _ = Fintype.card {x : α // (x : C) ∈ W2} := by
        simpa [α] using (card_subtype_cand cand W2 hW2).symm
  let e : {x : α // (x : C) ∈ W1} ≃ {x : α // (x : C) ∈ W2} :=
    Fintype.equivOfCardEq hcard'
  let σ : Equiv.Perm α := Equiv.extendSubtype e
  let τ : Equiv.Perm C := Equiv.Perm.ofSubtype (p := fun x : C => x ∈ cand) σ
  have hsubset : W1.image τ ⊆ W2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyW1, rfl⟩
    have hyCand : y ∈ cand := hW1 hyW1
    have hy' : (⟨y, hyCand⟩ : α).1 ∈ W1 := by
      simpa using hyW1
    have hmem : (σ ⟨y, hyCand⟩).1 ∈ W2 := by
      have := Equiv.extendSubtype_mem (e := e) ⟨y, hyCand⟩ hy'
      simpa [σ] using this
    have hτ : τ y = (σ ⟨y, hyCand⟩).1 := by
      simpa [τ] using
        (Equiv.Perm.ofSubtype_apply_of_mem (p := fun x : C => x ∈ cand) σ hyCand)
    simpa [hτ] using hmem
  have hcardW : W2.card ≤ (W1.image τ).card := by
    have hcardImg : (W1.image τ).card = W1.card := by
      simpa using Finset.card_image_of_injective (s := W1) (f := τ) τ.injective
    simpa [hcard, hcardImg]
  have hW : W1.image τ = W2 := Finset.eq_of_subset_of_card_le hsubset hcardW
  have hCand : cand.image τ = cand := by
    have hsubsetCand : cand.image τ ⊆ cand := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hy' :
          (fun x : C => x ∈ cand) (τ y) ↔ (fun x : C => x ∈ cand) y := by
        simpa [τ] using
          (Equiv.Perm.ofSubtype_apply_mem_iff_mem (p := fun x : C => x ∈ cand) σ y)
      exact (hy'.2 hy)
    have hcardCand : cand.card ≤ (cand.image τ).card := by
      have hcardImg : (cand.image τ).card = cand.card := by
        simpa using Finset.card_image_of_injective (s := cand) (f := τ) τ.injective
      simpa [hcardImg]
    exact Finset.eq_of_subset_of_card_le hsubsetCand hcardCand
  exact ⟨τ, hW, hCand⟩

lemma subset_cand_iff_image_subset (cand A : Finset C) (τ : Equiv.Perm C)
    (hCand : cand.image τ = cand) :
    A ⊆ cand ↔ A.image τ.symm ⊆ cand := by
  constructor
  · intro hA x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyA, rfl⟩
    have hyCand : y ∈ cand := hA hyA
    have hy' : y ∈ cand.image τ := by
      simpa [hCand] using hyCand
    rcases Finset.mem_image.mp hy' with ⟨z, hz, hzy⟩
    have hzy' : τ.symm y = z := by
      have := congrArg τ.symm hzy
      simpa using this.symm
    simpa [hzy'] using hz
  · intro hA x hx
    have hx' : τ.symm x ∈ cand := by
      exact hA (Finset.mem_image_of_mem _ hx)
    have hxCand : x ∈ cand.image τ := by
      simpa using (Finset.mem_image_of_mem τ hx')
    simpa [hCand] using hxCand

lemma subset_cand_image_iff (cand A : Finset C) (τ : Equiv.Perm C) :
    A ⊆ cand.image τ ↔ A.image τ.symm ⊆ cand := by
  constructor
  · intro hA x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyA, rfl⟩
    have hyCand : y ∈ cand.image τ := hA hyA
    rcases Finset.mem_image.mp hyCand with ⟨z, hz, hzy⟩
    have hzy' : τ.symm y = z := by
      have := congrArg τ.symm hzy
      simpa using this.symm
    simpa [hzy'] using hz
  · intro hA x hx
    have hx' : τ.symm x ∈ cand := by
      exact hA (Finset.mem_image_of_mem _ hx)
    simpa using (Finset.mem_image_of_mem τ hx')

lemma mem_ballotSpaceC_iff_image_perm (cand A : Finset C) (τ : Equiv.Perm C) :
    A ∈ ballotSpaceC (cand.image τ) ↔ A.image τ.symm ∈ ballotSpaceC cand := by
  constructor
  · intro hA
    rcases mem_ballotSpaceC_iff.mp hA with ⟨hsub, hne⟩
    have hsub' := (subset_cand_image_iff cand A τ).1 hsub
    have hne' : (A.image τ.symm).Nonempty := hne.image _
    exact mem_ballotSpaceC_iff.mpr ⟨hsub', hne'⟩
  · intro hA
    rcases mem_ballotSpaceC_iff.mp hA with ⟨hsub, hne⟩
    have hsub' := (subset_cand_image_iff cand A τ).2 hsub
    have hne' : A.Nonempty := Finset.Nonempty.of_image hne
    exact mem_ballotSpaceC_iff.mpr ⟨hsub', hne'⟩

lemma mem_ballotSpaceC_iff_image (cand A : Finset C) (τ : Equiv.Perm C)
    (hCand : cand.image τ = cand) :
    A ∈ ballotSpaceC cand ↔ A.image τ.symm ∈ ballotSpaceC cand := by
  constructor
  · intro hA
    rcases mem_ballotSpaceC_iff.mp hA with ⟨hsub, hne⟩
    have hsub' := (subset_cand_iff_image_subset cand A τ hCand).1 hsub
    have hne' : (A.image τ.symm).Nonempty := hne.image _
    exact mem_ballotSpaceC_iff.mpr ⟨hsub', hne'⟩
  · intro hA
    rcases mem_ballotSpaceC_iff.mp hA with ⟨hsub, hne⟩
    have hsub' := (subset_cand_iff_image_subset cand A τ hCand).2 hsub
    have hne' : A.Nonempty := Finset.Nonempty.of_image hne
    exact mem_ballotSpaceC_iff.mpr ⟨hsub', hne'⟩

lemma ballotSpaceC_nonempty_image (cand : Finset C) (τ : Equiv.Perm C)
    (hne : (ballotSpaceC cand).Nonempty) :
    (ballotSpaceC (cand.image τ)).Nonempty := by
  rcases hne with ⟨A, hA⟩
  refine ⟨A.image τ, ?_⟩
  rcases mem_ballotSpaceC_iff.mp hA with ⟨hsub, hAne⟩
  refine mem_ballotSpaceC_iff.mpr ?_
  constructor
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
    exact Finset.mem_image_of_mem τ (hsub ha)
  · rcases hAne with ⟨a, ha⟩
    exact ⟨τ a, Finset.mem_image_of_mem τ ha⟩

lemma IsBallotVector.permute (cand : Finset C) (τ : Equiv.Perm C) (q : Vector C)
    (hzero : IsBallotVector cand q) :
    IsBallotVector (cand.image τ) (permuteVector τ q) := by
  intro A hA
  have hA' : A.image τ.symm ∉ ballotSpaceC cand := by
    intro hAin
    rcases mem_ballotSpaceC_iff.mp hAin with ⟨hsub, hne⟩
    have hsub' : A ⊆ cand.image τ := by
      intro c hc
      refine Finset.mem_image.mpr ?_
      refine ⟨τ.symm c, ?_, by simp⟩
      exact hsub (Finset.mem_image.mpr ⟨c, hc, by simp⟩)
    have hne' : A.Nonempty := by
      rcases hne with ⟨x, hx⟩
      rcases Finset.mem_image.mp hx with ⟨y, hy, _⟩
      exact ⟨y, hy⟩
    exact hA (mem_ballotSpaceC_iff.mpr ⟨hsub', hne'⟩)
  simpa [permuteVector] using hzero (A.image τ.symm) hA'

/-- Candidate-set restricted ballot-count invariance for electorate-polymorphic rules. -/
def Rule.BallotCountInvariant (f : Rule C) (cand : Finset C) : Prop :=
  ∀ {V V' : Type u} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (P : Profile V C) (Q : Profile V' C),
      P.candidates = cand →
      Q.candidates = cand →
      profileVectorRat P = profileVectorRat Q →
      f P = f Q

lemma Rule.BallotCountInvariant.image (f : Rule C) (cand : Finset C) (τ : Equiv.Perm C)
    (hbc : Rule.BallotCountInvariant f cand) (hneu : Rule.Neutral f) :
    Rule.BallotCountInvariant f (cand.image τ) := by
  intro V W _ _ _ _ P Q hPcand hQcand hvec
  let P0 : Profile V C := Profile.permuteCandidates τ.symm P
  let Q0 : Profile W C := Profile.permuteCandidates τ.symm Q
  have hImgCand : (cand.image τ).image τ.symm = cand := by
    simpa [Profile.permuteCommittee] using
      (Profile.permuteCommittee_symm (τ := τ.symm) (W := cand))
  have hPcand0 : P0.candidates = cand := by
    calc
      P0.candidates = P.candidates.image τ.symm := by rfl
      _ = (cand.image τ).image τ.symm := by simpa [hPcand]
      _ = cand := hImgCand
  have hQcand0 : Q0.candidates = cand := by
    calc
      Q0.candidates = Q.candidates.image τ.symm := by rfl
      _ = (cand.image τ).image τ.symm := by simpa [hQcand]
      _ = cand := hImgCand
  have hvec0 : profileVectorRat P0 = profileVectorRat Q0 := by
    ext A
    simp [P0, Q0, profileVectorRat_permuteCandidates, hvec]
  have hP0Q0 : f P0 = f Q0 := hbc P0 Q0 hPcand0 hQcand0 hvec0
  have hperm : Profile.permuteCommittees τ.symm (f P) = Profile.permuteCommittees τ.symm (f Q) := by
    calc
      Profile.permuteCommittees τ.symm (f P) = f P0 := by
        simpa [P0] using (hneu P τ.symm).symm
      _ = f Q0 := hP0Q0
      _ = Profile.permuteCommittees τ.symm (f Q) := by
        simpa [Q0] using hneu Q τ.symm
  have hperm' := congrArg (Profile.permuteCommittees τ) hperm
  simpa [Profile.permuteCommittees_symm] using hperm'

lemma profileVectorRat_ballotSpace_zero {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) :
    IsBallotVector P.candidates (profileVectorRat P) := by
  intro A hA
  have hnotBallot : ¬ P.IsBallot A := by
    intro hBallot
    exact hA (mem_ballotSpaceC_iff.mpr hBallot)
  have hcount : countBallot P A = 0 :=
    countBallot_eq_zero_of_not_ballot (P := P) (A := A) hnotBallot
  simp [profileVectorRat, hcount]

lemma profileVectorRat_ballotSpace_zero_of_candidates {V : Type u}
    [Fintype V] [DecidableEq V] (P : Profile V C) (cand : Finset C)
    (hcand : P.candidates = cand) :
    IsBallotVector cand (profileVectorRat P) := by
  intro A hA
  have hA' : A ∉ ballotSpaceC P.candidates := by simpa [hcand] using hA
  exact profileVectorRat_ballotSpace_zero (P := P) A hA'

lemma ballotSpaceC_nonempty_of_profile {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (P : Profile V C) : (ballotSpaceC P.candidates).Nonempty := by
  classical
  let v0 : V := Classical.choice (inferInstance : Nonempty V)
  refine ⟨P.approves v0, ?_⟩
  exact mem_ballotSpaceC_iff.mpr ⟨P.approves_subset v0, P.approves_nonempty v0⟩

/-- Packaged profile witness over an arbitrary finite electorate type. -/
structure ProfileRep (C : Type*) [DecidableEq C] where
  V : Type u
  instFintype : Fintype V
  instDecidableEq : DecidableEq V
  profile : Profile V C

attribute [instance] ProfileRep.instFintype ProfileRep.instDecidableEq

/-- Rational ballot-vector representation by a profile witness. -/
structure RatRep.{uC, uV} {C : Type uC} [DecidableEq C] (cand : Finset C) (q : Vector C) where
  rep : ProfileRep.{uV} C
  candidates_eq : rep.profile.candidates = cand
  vector_eq : profileVectorRat rep.profile = q

/-- Canonical representation witness induced by a concrete profile. -/
def RatRep.ofProfile {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) : RatRep P.candidates (profileVectorRat P) where
  rep :=
    { V := V
      instFintype := inferInstance
      instDecidableEq := inferInstance
      profile := P }
  candidates_eq := rfl
  vector_eq := rfl

/-- Sum two representations over the same candidate set. -/
def RatRep.sum {cand : Finset C} {q1 q2 : Vector C}
    (rep1 : RatRep cand q1) (rep2 : RatRep cand q2) :
    RatRep cand (q1 + q2) where
  rep :=
    { V := Sum rep1.rep.V rep2.rep.V
      instFintype := inferInstance
      instDecidableEq := inferInstance
      profile :=
        Profile.sumProfiles rep1.rep.profile rep2.rep.profile
          (by
            calc
              rep1.rep.profile.candidates = cand := rep1.candidates_eq
              _ = rep2.rep.profile.candidates := rep2.candidates_eq.symm) }
  candidates_eq := by
    change
      (Profile.sumProfiles rep1.rep.profile rep2.rep.profile
        (by
          calc
            rep1.rep.profile.candidates = cand := rep1.candidates_eq
            _ = rep2.rep.profile.candidates := rep2.candidates_eq.symm)).candidates = cand
    simpa [Profile.sumProfiles] using rep1.candidates_eq
  vector_eq := by
    have hvec :=
      profileVectorRat_sumProfiles
        (P := rep1.rep.profile)
        (Q := rep2.rep.profile)
        (hcand := by
          calc
            rep1.rep.profile.candidates = cand := rep1.candidates_eq
            _ = rep2.rep.profile.candidates := rep2.candidates_eq.symm)
    funext A
    simpa [Pi.add_apply, rep1.vector_eq, rep2.vector_eq] using congrFun hvec A

/-- Transport a representation under candidate permutation. -/
def RatRep.permute (τ : Equiv.Perm C) {cand : Finset C} {q : Vector C}
    (rep : RatRep cand q) : RatRep (cand.image τ) (permuteVector τ q) where
  rep :=
    { V := rep.rep.V
      instFintype := inferInstance
      instDecidableEq := inferInstance
      profile := Profile.permuteCandidates τ rep.rep.profile }
  candidates_eq := by
    calc
      (Profile.permuteCandidates τ rep.rep.profile).candidates
          = rep.rep.profile.candidates.image τ := rfl
      _ = cand.image τ := congrArg (fun S : Finset C => S.image τ) rep.candidates_eq
  vector_eq := by
    simpa [rep.vector_eq] using
      (permuteVector_profileVectorRat (τ := τ) (P := rep.rep.profile))

/-- Choice correspondence induced by a fixed rational representation witness. -/
def gRat (f : Rule C) (cand : Finset C) (q : Vector C)
    (rep : RatRep cand q) : Finset (Finset C) :=
  f rep.rep.profile

/-- `gHat` is the representation-explicit extension. -/
abbrev gHat (f : Rule C) (cand : Finset C) (q : Vector C)
    (rep : RatRep cand q) : Finset (Finset C) :=
  gRat f cand q rep

lemma gHat_nonempty (f : Rule C) (cand : Finset C) (q : Vector C)
    (rep : RatRep cand q) (k : ℕ) (hwf : Rule.WellFormed f k) :
    (gHat f cand q rep).Nonempty := by
  simpa [gHat, gRat] using (hwf rep.rep.profile).1

lemma gHat_eq_of_rep (f : Rule C) (cand : Finset C) (q : Vector C)
    (rep1 rep2 : RatRep cand q) (hbc : Rule.BallotCountInvariant f cand) :
    gHat f cand q rep1 = gHat f cand q rep2 := by
  have hvec : profileVectorRat rep1.rep.profile = profileVectorRat rep2.rep.profile := by
    calc
      profileVectorRat rep1.rep.profile = q := rep1.vector_eq
      _ = profileVectorRat rep2.rep.profile := rep2.vector_eq.symm
  have hEq : f rep1.rep.profile = f rep2.rep.profile :=
    hbc rep1.rep.profile rep2.rep.profile rep1.candidates_eq rep2.candidates_eq hvec
  simpa [gHat, gRat] using hEq

lemma gHat_consistent (f : Rule C) (hcons : Rule.Consistent f)
    (cand : Finset C) (q1 q2 : Vector C)
    (rep1 : RatRep cand q1) (rep2 : RatRep cand q2)
    (hinter : (gHat f cand q1 rep1 ∩ gHat f cand q2 rep2).Nonempty) :
    gHat f cand (q1 + q2) (RatRep.sum rep1 rep2) =
      gHat f cand q1 rep1 ∩ gHat f cand q2 rep2 := by
  exact hcons rep1.rep.profile rep2.rep.profile
    (by simpa [rep1.candidates_eq, rep2.candidates_eq]) hinter

lemma gHat_neutral (f : Rule C) (hneu : Rule.Neutral f)
    (cand : Finset C) (q : Vector C) (rep : RatRep cand q)
    (τ : Equiv.Perm C) :
    gHat f (cand.image τ) (permuteVector τ q) (RatRep.permute τ rep) =
      permuteCommittees τ (gHat f cand q rep) := by
  exact hneu rep.rep.profile τ

lemma gHat_profileVectorRat (f : Rule C) {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) :
    gHat f P.candidates (profileVectorRat P) (RatRep.ofProfile P) = f P := by
  rfl

end DongLederer
