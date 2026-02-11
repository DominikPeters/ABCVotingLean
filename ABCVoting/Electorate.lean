import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

open Finset

abbrev Electorate (U : Type*) [DecidableEq U] (S : Finset U) := {u // u ∈ S}
abbrev Agenda (A : Type*) [DecidableEq A] (T : Finset A) := {a // a ∈ T}

namespace Electorate

variable {U : Type*} [DecidableEq U]

instance instFintype (S : Finset U) : Fintype (Electorate U S) :=
  Fintype.ofFinset S (by
    intro u
    exact Iff.rfl)

def liftVoter {S : Finset U} (u : U) :
    Electorate U S → Electorate U (insert u S)
  | ⟨v, hv⟩ => ⟨v, by simp [hv]⟩

def newVoter {S : Finset U} (u : U) (_hu : u ∉ S) :
    Electorate U (insert u S) :=
  ⟨u, by simp⟩

end Electorate

namespace Agenda

variable {A : Type*} [DecidableEq A]

instance instFintype (T : Finset A) : Fintype (Agenda A T) :=
  Fintype.ofFinset T (by
    intro a
    exact Iff.rfl)

end Agenda
