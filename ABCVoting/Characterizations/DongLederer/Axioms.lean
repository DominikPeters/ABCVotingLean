import Mathlib.Data.Finset.Powerset

import ABCVoting.Characterizations.DongLederer.Profiles

open Finset

namespace DongLederer

open Profile

universe u

variable {C : Type*} [DecidableEq C]

/--
An electorate-polymorphic ABC voting rule.
For each finite electorate type `V`, it maps profiles over `V` to a set of committees.
-/
def Rule (C : Type*) [DecidableEq C] :=
  {V : Type u} → [Fintype V] → [DecidableEq V] → Profile V C → Finset (Finset C)

/-- A committee is a size-`k` subset of the candidate set of a profile. -/
def IsCommittee {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) (k : ℕ) (W : Finset C) : Prop :=
  W ⊆ P.candidates ∧ W.card = k

/-- All size-`k` committees for a profile. -/
def Committees {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) (k : ℕ) : Finset (Finset C) :=
  P.candidates.powerset.filter (fun W => W.card = k)

/-- Well-formedness: output nonempty, and every output is a size-`k` committee. -/
def Rule.WellFormed (f : Rule C) (k : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (P : Profile V C),
    (f P).Nonempty ∧ ∀ W ∈ f P, IsCommittee P k W

/-- Non-imposing in the electorate-polymorphic setting. -/
def Rule.NonImposing (f : Rule C) (candidates : Finset C) (k : ℕ) : Prop :=
  ∀ W, W ⊆ candidates → W.card = k →
    ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V) (P : Profile V C),
      P.candidates = candidates ∧ f P = {W}

-- ==========================================================================
-- BASIC AXIOMS
-- ==========================================================================

/-- Anonymity: permuting voters does not change outcomes. -/
def Rule.Anonymous (f : Rule C) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) (π : Equiv.Perm V),
      f (permuteVoters π P) = f P

/-- Neutrality: permuting candidates permutes outcomes. -/
def Rule.Neutral (f : Rule C) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) (τ : Equiv.Perm C),
      f (permuteCandidates τ P) = permuteCommittees τ (f P)

/--
Consistency: when profiles over disjointly tagged electorates share a candidate set
and have overlapping winner sets, winners of the sum are exactly the intersection.
-/
def Rule.Consistent (f : Rule C) : Prop :=
  ∀ {V V' : Type u} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (P : Profile V C) (Q : Profile V' C) (hcand : P.candidates = Q.candidates),
      (f P ∩ f Q).Nonempty →
        f (sumProfiles P Q hcand) = f P ∩ f Q

-- ==========================================================================
-- WEAK EFFICIENCY
-- ==========================================================================

/-- Candidates approved by at least one voter. -/
def Profile.approvedCandidates {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) : Finset C :=
  (Finset.univ : Finset V).biUnion P.approves

/-- Replace candidate `c` by `c'` in a committee. -/
def replaceCandidate (W : Finset C) (c c' : C) : Finset C :=
  insert c' (W.erase c)

/-- Weak efficiency in the electorate-polymorphic setting. -/
def Rule.WeaklyEfficient (f : Rule C) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) (W : Finset C),
      W ∈ f P →
        ∀ c ∈ W,
          c ∉ P.approvedCandidates →
            ∀ c' ∈ P.candidates \ W,
              replaceCandidate W c c' ∈ f P

-- ==========================================================================
-- INDEPENDENCE OF LOSERS
-- ==========================================================================

/--
Independence of losers: if voters only remove approvals of candidates outside `W`,
then `W` remains a winner.
-/
def Rule.IndependenceOfLosers (f : Rule C) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (P Q : Profile V C) (W : Finset C),
      W ∈ f P →
        P.candidates = Q.candidates →
        (∀ v, Q.approves v ⊆ P.approves v ∧ W ∩ Q.approves v = W ∩ P.approves v) →
        W ∈ f Q

-- ==========================================================================
-- CHOICE SET CONVEXITY
-- ==========================================================================

/--
Choice-set convexity: if `W` and `W'` win, then every committee between them wins.
-/
def Rule.ChoiceSetConvex (f : Rule C) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (P : Profile V C) (W W' W'' : Finset C),
      W ∈ f P →
        W' ∈ f P →
          W ∩ W' ⊆ W'' →
          W'' ⊆ W ∪ W' →
          W'' ∈ f P

end DongLederer
