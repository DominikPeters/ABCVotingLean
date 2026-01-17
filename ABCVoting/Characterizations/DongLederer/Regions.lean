import Mathlib.Data.Set.Lattice

import ABCVoting.Characterizations.DongLederer.Axioms
import ABCVoting.Characterizations.DongLederer.Vectors

open Finset

namespace DongLederer

open Profile

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

abbrev Vector (C : Type*) [DecidableEq C] := Finset C → ℚ

def permuteVector (τ : Equiv.Perm C) (v : Vector C) : Vector C :=
  fun A => v (A.image τ.symm)

/-- Rational winner region for a committee. -/
def winnerRegionRat (f : Rule V C) (W : Finset C) : Set (Vector C) :=
  {v | ∃ P : Profile V C, profileVectorRat P = v ∧ W ∈ f P}

lemma mem_winnerRegionRat (f : Rule V C) (P : Profile V C) (W : Finset C)
    (hW : W ∈ f P) : profileVectorRat P ∈ winnerRegionRat f W := by
  exact ⟨P, rfl, hW⟩

lemma permuteVector_profileVectorRat (τ : Equiv.Perm C) (P : Profile V C) :
    profileVectorRat (Profile.permuteCandidates τ P) =
      permuteVector τ (profileVectorRat P) := by
  funext A
  simp [permuteVector, profileVectorRat_permuteCandidates]

lemma winnerRegionRat_add (f : Rule V C) (hcons : Rule.Consistent f)
    (P Q : Profile V C) (hcand : P.candidates = Q.candidates)
    (hdis : Profile.Disjoint P Q) (W : Finset C)
    (hWP : W ∈ f P) (hWQ : W ∈ f Q) :
    profileVectorRat (Profile.add P Q hcand hdis) ∈ winnerRegionRat f W := by
  have hnonempty : (f P ∩ f Q).Nonempty := by
    refine ⟨W, ?_⟩
    exact Finset.mem_inter.mpr ⟨hWP, hWQ⟩
  have hcons' := hcons P Q hcand hdis hnonempty
  have hW : W ∈ f (Profile.add P Q hcand hdis) := by
    have hW' : W ∈ f P ∩ f Q := by
      exact Finset.mem_inter.mpr ⟨hWP, hWQ⟩
    simpa [hcons'] using hW'
  exact ⟨Profile.add P Q hcand hdis, rfl, hW⟩

lemma winnerRegionRat_anonymous (f : Rule V C) (hanon : Rule.Anonymous f)
    (P : Profile V C) (W : Finset C) (hW : W ∈ f P) (π : Equiv.Perm V) :
    profileVectorRat P ∈ winnerRegionRat f W := by
  have hW' : W ∈ f (Profile.permuteVoters π P) := by
    simpa [hanon P π] using hW
  have hvec : profileVectorRat (Profile.permuteVoters π P) = profileVectorRat P := by
    simpa using profileVectorRat_permuteVoters (π := π) (P := P)
  exact ⟨Profile.permuteVoters π P, hvec, hW'⟩

lemma winnerRegionRat_neutral (f : Rule V C) (hneu : Rule.Neutral f)
    (P : Profile V C) (W : Finset C) (hW : W ∈ f P) (τ : Equiv.Perm C) :
    permuteVector τ (profileVectorRat P) ∈
      winnerRegionRat f (Profile.permuteCommittee τ W) := by
  have hW' : Profile.permuteCommittee τ W ∈ f (Profile.permuteCandidates τ P) := by
    have hmem : Profile.permuteCommittee τ W ∈
        Profile.permuteCommittees τ (f P) := by
      exact Finset.mem_image_of_mem _ hW
    simpa [hneu P τ] using hmem
  refine ⟨Profile.permuteCandidates τ P, ?_, hW'⟩
  simpa [permuteVector] using permuteVector_profileVectorRat (τ := τ) (P := P)

end DongLederer
