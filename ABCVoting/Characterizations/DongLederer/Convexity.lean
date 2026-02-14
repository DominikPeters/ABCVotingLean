import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Rat.Cast.Defs

import ABCVoting.Characterizations.DongLederer.Axioms
import ABCVoting.Characterizations.DongLederer.Vectors

namespace DongLederer

open Profile

universe u

variable {C : Type*} [DecidableEq C]

lemma winner_sumProfiles (f : Rule C) (hcons : Rule.Consistent f)
    {V V' : Type u} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (P : Profile V C) (Q : Profile V' C) (hcand : P.candidates = Q.candidates)
    (W : Finset C) (hWP : W ∈ f P) (hWQ : W ∈ f Q) :
    W ∈ f (Profile.sumProfiles P Q hcand) := by
  have hnonempty : (f P ∩ f Q).Nonempty :=
    ⟨W, Finset.mem_inter.mpr ⟨hWP, hWQ⟩⟩
  have hcons' := hcons P Q hcand hnonempty
  have hW' : W ∈ f P ∩ f Q := Finset.mem_inter.mpr ⟨hWP, hWQ⟩
  simpa [hcons'] using hW'

/--
Canonical `n+1` duplication in the type-level electorate model.
This is the direct replacement for disjointify-based duplication.
-/
def duplicateProfileCanonical {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) (n : ℕ) : Profile (V × Fin (n + 1)) C :=
  duplicateProfile P (n + 1)

lemma profileVectorRat_duplicateProfileCanonical {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) (n : ℕ) :
    profileVectorRat (duplicateProfileCanonical P n) =
      fun A => ((n + 1 : ℕ) : ℚ) * profileVectorRat P A := by
  simpa [duplicateProfileCanonical] using
    profileVectorRat_duplicate (P := P) (n := n + 1)

end DongLederer
