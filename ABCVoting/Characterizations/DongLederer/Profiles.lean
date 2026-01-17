import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image

open Finset

namespace DongLederer

/--
A profile consists of a finite electorate, a finite candidate set, and
an approval ballot for each voter. We require ballots to be nonempty
and contained in the candidate set.
-/
structure Profile (V C : Type*) [DecidableEq V] [DecidableEq C] where
  voters : Finset V
  candidates : Finset C
  approves : V → Finset C
  approves_subset : ∀ v ∈ voters, approves v ⊆ candidates
  approves_nonempty : ∀ v ∈ voters, (approves v).Nonempty
  voters_nonempty : voters.Nonempty

namespace Profile

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- A ballot is any nonempty subset of the candidate set. -/
def IsBallot (P : Profile V C) (A : Finset C) : Prop :=
  A ⊆ P.candidates ∧ A.Nonempty

/-- Two profiles are disjoint if their electorates are disjoint. -/
def Disjoint (P Q : Profile V C) : Prop :=
  _root_.Disjoint P.voters Q.voters

/--
Add two disjoint profiles with the same candidate set by taking the union of voters
and reusing each voter's ballot from the appropriate profile.
-/
def add (P Q : Profile V C) (hcand : P.candidates = Q.candidates)
    (_hdis : Disjoint P Q) : Profile V C where
  voters := P.voters ∪ Q.voters
  candidates := P.candidates
  approves := fun v => if h : v ∈ P.voters then P.approves v else Q.approves v
  approves_subset := by
    intro v hv
    by_cases hP : v ∈ P.voters
    · simpa [hP] using P.approves_subset v hP
    · have hQ : v ∈ Q.voters := by
        rcases Finset.mem_union.mp hv with hvP | hvQ
        · exact (hP hvP).elim
        · exact hvQ
      have hsubset := Q.approves_subset v hQ
      simpa [hP, hcand] using hsubset
  approves_nonempty := by
    intro v hv
    by_cases hP : v ∈ P.voters
    · simpa [hP] using P.approves_nonempty v hP
    · have hQ : v ∈ Q.voters := by
        rcases Finset.mem_union.mp hv with hvP | hvQ
        · exact (hP hvP).elim
        · exact hvQ
      simpa [hP] using Q.approves_nonempty v hQ
  voters_nonempty := by
    rcases P.voters_nonempty with ⟨v, hv⟩
    exact ⟨v, by exact Finset.mem_union.mpr (Or.inl hv)⟩

@[simp] lemma add_voters (P Q : Profile V C) (hcand : P.candidates = Q.candidates)
    (hdis : Disjoint P Q) :
    (add P Q hcand hdis).voters = P.voters ∪ Q.voters := rfl

@[simp] lemma add_candidates (P Q : Profile V C) (hcand : P.candidates = Q.candidates)
    (hdis : Disjoint P Q) :
    (add P Q hcand hdis).candidates = P.candidates := rfl

@[simp] lemma add_approves_left (P Q : Profile V C) (hcand : P.candidates = Q.candidates)
    (hdis : Disjoint P Q) {v : V} (hv : v ∈ P.voters) :
    (add P Q hcand hdis).approves v = P.approves v := by
  simp [add, hv]

@[simp] lemma add_approves_right (P Q : Profile V C) (hcand : P.candidates = Q.candidates)
    (hdis : Disjoint P Q) {v : V} (hv : v ∈ Q.voters) :
    (add P Q hcand hdis).approves v = Q.approves v := by
  have hP : v ∉ P.voters := by
    intro hvP
    exact (Finset.disjoint_left.mp hdis) hvP hv
  simp [add, hP]

/-- Rename voters using a permutation. -/
def permuteVoters (π : Equiv.Perm V) (P : Profile V C) : Profile V C where
  voters := P.voters.image π
  candidates := P.candidates
  approves := fun v => P.approves (π.symm v)
  approves_subset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
    simpa using P.approves_subset v0 hv0
  approves_nonempty := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
    simpa using P.approves_nonempty v0 hv0
  voters_nonempty := by
    rcases P.voters_nonempty with ⟨v0, hv0⟩
    exact ⟨π v0, Finset.mem_image_of_mem π hv0⟩

/-- Relabel voters using an equivalence to a new voter type. -/
def relabelVoters {V' : Type*} [DecidableEq V'] (e : V ≃ V') (P : Profile V C) :
    Profile V' C where
  voters := P.voters.image e
  candidates := P.candidates
  approves := fun v => P.approves (e.symm v)
  approves_subset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
    simpa using P.approves_subset v0 hv0
  approves_nonempty := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
    simpa using P.approves_nonempty v0 hv0
  voters_nonempty := by
    rcases P.voters_nonempty with ⟨v0, hv0⟩
    exact ⟨e v0, Finset.mem_image_of_mem e hv0⟩

/-- Rename candidates using a permutation. -/
def permuteCandidates (τ : Equiv.Perm C) (P : Profile V C) : Profile V C where
  voters := P.voters
  candidates := P.candidates.image τ
  approves := fun v => (P.approves v).image τ
  approves_subset := by
    intro v hv
    refine (Finset.image_subset_iff.2 ?_)
    intro c hc
    exact Finset.mem_image_of_mem τ (P.approves_subset v hv hc)
  approves_nonempty := by
    intro v hv
    rcases P.approves_nonempty v hv with ⟨c, hc⟩
    exact ⟨τ c, Finset.mem_image_of_mem τ hc⟩
  voters_nonempty := P.voters_nonempty

/-- Apply a candidate permutation to a committee. -/
def permuteCommittee (τ : Equiv.Perm C) (W : Finset C) : Finset C :=
  W.image τ

/-- Apply a candidate permutation to a set of committees. -/
def permuteCommittees (τ : Equiv.Perm C) (S : Finset (Finset C)) : Finset (Finset C) :=
  S.image (permuteCommittee τ)

@[simp] lemma permuteCommittee_symm (τ : Equiv.Perm C) (W : Finset C) :
    permuteCommittee τ (permuteCommittee τ.symm W) = W := by
  simp [permuteCommittee, Finset.image_image]

@[simp] lemma permuteCommittees_symm (τ : Equiv.Perm C) (S : Finset (Finset C)) :
    permuteCommittees τ (permuteCommittees τ.symm S) = S := by
  classical
  ext W
  constructor
  · intro hW
    rcases Finset.mem_image.mp hW with ⟨W', hW', rfl⟩
    rcases Finset.mem_image.mp hW' with ⟨W0, hW0, rfl⟩
    simpa using hW0
  · intro hW
    refine Finset.mem_image.mpr ?_
    refine ⟨permuteCommittee τ.symm W, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨W, hW, rfl⟩
    · simpa using (permuteCommittee_symm (τ := τ) (W := W))

-- ============================================================================
-- SUM OF PROFILES WITH DIFFERENT VOTER TYPES
-- ============================================================================

/--
Disjointly merge two profiles by tagging voters with `Sum.inl`/`Sum.inr`.
This avoids any disjointness side condition on voter sets.
-/
def sumProfiles {V' : Type*} [DecidableEq V'] (P : Profile V C) (Q : Profile V' C)
    (hcand : P.candidates = Q.candidates) : Profile (Sum V V') C where
  voters := P.voters.image Sum.inl ∪ Q.voters.image Sum.inr
  candidates := P.candidates
  approves := fun v =>
    match v with
    | Sum.inl v0 => P.approves v0
    | Sum.inr v0 => Q.approves v0
  approves_subset := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
      simpa using P.approves_subset v0 hv0
    · rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
      have hsubset := Q.approves_subset v0 hv0
      simpa [hcand] using hsubset
  approves_nonempty := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
      simpa using P.approves_nonempty v0 hv0
    · rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
      simpa using Q.approves_nonempty v0 hv0
  voters_nonempty := by
    rcases P.voters_nonempty with ⟨v0, hv0⟩
    exact ⟨Sum.inl v0, Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hv0))⟩

end Profile

end DongLederer
