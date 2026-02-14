import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum

open Finset

namespace DongLederer

/--
A profile over a type-level electorate.

All terms `v : V` are voters; there is no separate voter finset field.
Candidate sets remain explicit as finsets for compatibility with the current
Dong/Lederer development structure.
-/
structure Profile (V C : Type*) [Fintype V] [DecidableEq V] [DecidableEq C] where
  candidates : Finset C
  approves : V → Finset C
  approves_subset : ∀ v, approves v ⊆ candidates
  approves_nonempty : ∀ v, (approves v).Nonempty

namespace Profile

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- A ballot is any nonempty subset of the candidate set. -/
def IsBallot (P : Profile V C) (A : Finset C) : Prop :=
  A ⊆ P.candidates ∧ A.Nonempty

/-- Rename voters using a permutation. -/
def permuteVoters (π : Equiv.Perm V) (P : Profile V C) : Profile V C where
  candidates := P.candidates
  approves := fun v => P.approves (π.symm v)
  approves_subset := by
    intro v
    simpa using P.approves_subset (π.symm v)
  approves_nonempty := by
    intro v
    simpa using P.approves_nonempty (π.symm v)

/-- Relabel voters using an equivalence to a new voter type. -/
def relabelVoters {V' : Type*} [Fintype V'] [DecidableEq V'] (e : V ≃ V')
    (P : Profile V C) : Profile V' C where
  candidates := P.candidates
  approves := fun v => P.approves (e.symm v)
  approves_subset := by
    intro v
    simpa using P.approves_subset (e.symm v)
  approves_nonempty := by
    intro v
    simpa using P.approves_nonempty (e.symm v)

/-- Rename candidates using a permutation. -/
def permuteCandidates (τ : Equiv.Perm C) (P : Profile V C) : Profile V C where
  candidates := P.candidates.image τ
  approves := fun v => (P.approves v).image τ
  approves_subset := by
    intro v c hc
    rcases Finset.mem_image.mp hc with ⟨c0, hc0, rfl⟩
    exact Finset.mem_image_of_mem τ (P.approves_subset v hc0)
  approves_nonempty := by
    intro v
    rcases P.approves_nonempty v with ⟨c, hc⟩
    exact ⟨τ c, Finset.mem_image_of_mem τ hc⟩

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

/--
Disjoint sum by tagging voters with `Sum.inl`/`Sum.inr`.
This is the canonical merge operation in the type-level electorate model.
-/
def sumProfiles {V' : Type*} [Fintype V'] [DecidableEq V']
    (P : Profile V C) (Q : Profile V' C) (hcand : P.candidates = Q.candidates) :
    Profile (Sum V V') C where
  candidates := P.candidates
  approves := fun v =>
    match v with
    | Sum.inl v0 => P.approves v0
    | Sum.inr v0 => Q.approves v0
  approves_subset := by
    intro v
    cases v with
    | inl v0 =>
        simpa using P.approves_subset v0
    | inr v0 =>
        have hsubset := Q.approves_subset v0
        simpa [hcand] using hsubset
  approves_nonempty := by
    intro v
    cases v with
    | inl v0 =>
        simpa using P.approves_nonempty v0
    | inr v0 =>
        simpa using Q.approves_nonempty v0

end Profile

end DongLederer
