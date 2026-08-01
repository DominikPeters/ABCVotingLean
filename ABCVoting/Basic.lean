import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic
import ABCVoting.Electorate

open Finset BigOperators

-- ============================================================================
-- THE SETUP
-- ============================================================================

/-- An ABC instance on finite voter/candidate types. -/
structure ABCInstance (V C : Type*) [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (k : ℕ) where
  approves : V → Finset C
  k_pos : 0 < k
  k_le_m : k ≤ Fintype.card C

namespace ABCInstance

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/--
Two ABC instances with the same approval ballots are equal.

The only data field of `ABCInstance` is `approves`; the remaining fields are
propositions, so equality follows by proof irrelevance.  As a consequence, every
function on `ABCInstance` is automatically extensional in the ballots.
-/
@[ext]
theorem ext_of_approves (inst inst' : ABCInstance V C k)
    (h : ∀ v, inst.approves v = inst'.approves v) : inst = inst' := by
  cases inst; cases inst'
  simp only [ABCInstance.mk.injEq]
  funext v; exact h v

-- Backward-compatible shims during migration.
@[simp] def voters (_inst : ABCInstance V C k) : Finset V := Finset.univ
@[simp] def candidates (_inst : ABCInstance V C k) : Finset C := Finset.univ

@[simp] lemma mem_voters (inst : ABCInstance V C k) (v : V) : v ∈ inst.voters := by
  simp [voters]

@[simp] lemma mem_candidates (inst : ABCInstance V C k) (c : C) : c ∈ inst.candidates := by
  simp [candidates]

@[simp] lemma voters_card (inst : ABCInstance V C k) : inst.voters.card = Fintype.card V := by
  simp [voters]

@[simp] lemma candidates_card (inst : ABCInstance V C k) :
    inst.candidates.card = Fintype.card C := by
  simp [candidates]

lemma approves_subset (inst : ABCInstance V C k) (v : V) (_hv : v ∈ inst.voters) :
    inst.approves v ⊆ inst.candidates := by
  intro c hc
  simp [candidates]

lemma voters_nonempty (inst : ABCInstance V C k) [Nonempty V] : inst.voters.Nonempty := by
  simpa [voters] using (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty)

lemma candidates_nonempty (inst : ABCInstance V C k) : inst.candidates.Nonempty := by
  have hcard : 0 < Fintype.card C := lt_of_lt_of_le inst.k_pos inst.k_le_m
  exact Finset.card_pos.mp (by simpa [candidates] using hcard)

def fromLegacy
    {U A : Type*} [DecidableEq U] [DecidableEq A]
    (S : Finset U) (T : Finset A) (k : ℕ)
    (approvesRaw : U → Finset A)
    (_hsub : ∀ u ∈ S, approvesRaw u ⊆ T)
    (hk : 0 < k) (hkm : k ≤ T.card) :
    ABCInstance (Electorate U S) (Agenda A T) k where
  approves := fun u => (approvesRaw u.1).subtype (· ∈ T)
  k_pos := hk
  k_le_m := by simpa [Agenda] using hkm

-- ============================================================================
-- UTILITY AND BASIC HELPER DEFINITIONS
-- ============================================================================

/--
Utility function: the number of approved candidates in a committee for a voter.
This counts how many candidates in the committee voter i approves.
-/
def utility (inst : ABCInstance V C k) (W : Finset C) (i : V) : ℕ :=
  (W ∩ inst.approves i).card

/--
Supporters of a candidate: the voters who approve that candidate.
-/
def supporters (inst : ABCInstance V C k) (c : C) : Finset V :=
  inst.voters.filter (c ∈ inst.approves ·)

/--
The set of candidates commonly approved by all voters in a group.
-/
def common_approvals (inst : ABCInstance V C k) (S : Finset V) : Finset C :=
  inst.candidates.filter fun c => ∀ v ∈ S, c ∈ inst.approves v

/--
The union of all candidates approved by any voter in a group S.
-/
def union_approvals (inst : ABCInstance V C k) (S : Finset V) : Finset C :=
  S.biUnion inst.approves

/--
A sorted list of candidates (for canonical iteration order).
-/
def candidates_list (inst : ABCInstance V C k) [LinearOrder C] : List C :=
  inst.candidates.sort (· ≤ ·)

/--
A group S is ℓ-large if it contains at least ℓn/k voters.
Formally: ℓ * |voters| ≤ |S| * k
-/
def is_l_large (inst : ABCInstance V C k) (S : Finset V) (l : ℕ) : Prop :=
  l * inst.voters.card ≤ S.card * k

-- ============================================================================
-- HELPER LEMMAS
-- ============================================================================

/--
If a group is ℓ-large with ℓ ≥ 1, then it must be nonempty.
-/
lemma l_large_nonempty (inst : ABCInstance V C k) (S : Finset V) (l : ℕ)
    (hl : l ≥ 1) (hV : 0 < Fintype.card V) (h_large : inst.is_l_large S l) : S.Nonempty := by
  unfold is_l_large at h_large
  exact Finset.card_pos.mp <| Nat.pos_of_mul_pos_right <|
    (Nat.mul_pos hl hV).trans_le h_large

/--
Characterization of membership in common_approvals.
-/
lemma mem_common_approvals_iff (inst : ABCInstance V C k) (S : Finset V) (c : C) :
    c ∈ inst.common_approvals S ↔ c ∈ inst.candidates ∧ ∀ v ∈ S, c ∈ inst.approves v := by
  simp [common_approvals, Finset.mem_filter]

noncomputable def restrictElectorate
    {U C : Type*} [DecidableEq U] [Fintype C] [DecidableEq C]
    {W : Finset U} (inst : ABCInstance (Electorate U W) C k)
    (S : Finset U) (hS : S ⊆ W) :
    ABCInstance (Electorate U S) C k where
  approves := fun u => inst.approves ⟨u.1, hS u.2⟩
  k_pos := inst.k_pos
  k_le_m := inst.k_le_m

end ABCInstance
