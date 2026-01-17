import Mathlib.Data.Finset.Powerset

import ABCVoting.Characterizations.DongLederer.Profiles

open Finset

namespace DongLederer

open Profile

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- An ABC voting rule maps profiles to a nonempty set of committees. -/
def Rule (V C : Type*) [DecidableEq V] [DecidableEq C] :=
  Profile V C → Finset (Finset C)

/-- A committee is a size-k subset of the candidate set of a profile. -/
def IsCommittee (P : Profile V C) (k : ℕ) (W : Finset C) : Prop :=
  W ⊆ P.candidates ∧ W.card = k

/-- All size-k committees for a profile. -/
def Committees (P : Profile V C) (k : ℕ) : Finset (Finset C) :=
  P.candidates.powerset.filter (fun W => W.card = k)

/-- Well-formedness: every output is a size-k committee and the choice set is nonempty. -/
def Rule.WellFormed (f : Rule V C) (k : ℕ) : Prop :=
  ∀ P, (f P).Nonempty ∧ ∀ W ∈ f P, IsCommittee P k W

/-- Non-imposing: every committee can be made the unique winner. -/
def Rule.NonImposing (f : Rule V C) (candidates : Finset C) (k : ℕ) : Prop :=
  ∀ W, W ⊆ candidates → W.card = k →
    ∃ P : Profile V C, P.candidates = candidates ∧ f P = {W}

-- ============================================================================
-- BASIC AXIOMS
-- ============================================================================

/-- Anonymity: permuting voters does not change the outcome. -/
def Rule.Anonymous (f : Rule V C) : Prop :=
  ∀ (P : Profile V C) (π : Equiv.Perm V), f (permuteVoters π P) = f P

/-- Neutrality: permuting candidates permutes the outcome. -/
def Rule.Neutral (f : Rule V C) : Prop :=
  ∀ (P : Profile V C) (τ : Equiv.Perm C),
    f (permuteCandidates τ P) = permuteCommittees τ (f P)

/--
Consistency: for disjoint profiles with a nonempty intersection of winners,
the winners of the sum are exactly the intersection.
-/
def Rule.Consistent (f : Rule V C) : Prop :=
  ∀ (P Q : Profile V C) (hcand : P.candidates = Q.candidates)
      (hdis : Profile.Disjoint P Q),
    (f P ∩ f Q).Nonempty →
      f (Profile.add P Q hcand hdis) = f P ∩ f Q

-- ============================================================================
-- WEAK EFFICIENCY
-- ============================================================================

/-- Candidates approved by at least one voter. -/
def Profile.approvedCandidates (P : Profile V C) : Finset C :=
  P.voters.biUnion P.approves

/-- Replace candidate c by c' in a committee. -/
def replaceCandidate (W : Finset C) (c c' : C) : Finset C :=
  insert c' (W.erase c)

/--
Weak efficiency: a unanimously unapproved candidate can be swapped out
for any other candidate without losing winning status.
-/
def Rule.WeaklyEfficient (f : Rule V C) : Prop :=
  ∀ (P : Profile V C) (W : Finset C),
    W ∈ f P →
      ∀ c ∈ W,
        c ∉ P.approvedCandidates →
          ∀ c' ∈ P.candidates \ W,
            replaceCandidate W c c' ∈ f P

-- ============================================================================
-- INDEPENDENCE OF LOSERS
-- ============================================================================

/--
Independence of losers: if voters only remove approvals of candidates outside W,
then W remains a winner.
-/
def Rule.IndependenceOfLosers (f : Rule V C) : Prop :=
  ∀ (P Q : Profile V C) (W : Finset C),
    W ∈ f P →
      P.voters = Q.voters →
      P.candidates = Q.candidates →
      (∀ v ∈ P.voters,
        Q.approves v ⊆ P.approves v ∧ W ∩ Q.approves v = W ∩ P.approves v) →
      W ∈ f Q

-- ============================================================================
-- CHOICE SET CONVEXITY
-- ============================================================================

/--
Choice set convexity: if W and W' win, then any committee between them wins.
-/
def Rule.ChoiceSetConvex (f : Rule V C) : Prop :=
  ∀ (P : Profile V C) (W W' W'' : Finset C),
    W ∈ f P →
      W' ∈ f P →
        W ∩ W' ⊆ W'' →
        W'' ⊆ W ∪ W' →
        W'' ∈ f P

end DongLederer
