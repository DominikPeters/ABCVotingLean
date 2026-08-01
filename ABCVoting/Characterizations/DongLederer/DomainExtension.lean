import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

import ABCVoting.Characterizations.DongLederer.Domain
import ABCVoting.Characterizations.DongLederer.RationalCone

namespace DongLederer

open Finset Profile

universe u

variable {C : Type*} [DecidableEq C]

/-!
This file reinstates the paper-level "domain extension" layer on top of the
refactored electorate-polymorphic core in `Domain.lean`.

The key idea is to keep the new core (`RatRep` as profile witness) and add a
bridge for natural ballot-count vectors, then package canonical extension
results in paper order.
-/

abbrev VectorZ (C : Type*) := Finset C → ℤ

def ballotVectorOne (cand : Finset C) : Finset C → ℕ :=
  fun A => if A ∈ ballotSpaceC cand then 1 else 0

def ballotVectorOneZ (cand : Finset C) : VectorZ C :=
  fun A => (ballotVectorOne cand A : ℤ)

def ballotVectorOneQ (cand : Finset C) : Vector C :=
  fun A => (ballotVectorOne cand A : ℚ)

def permuteVectorNat (τ : Equiv.Perm C) (v : Finset C → ℕ) : Finset C → ℕ :=
  fun A => v (A.image τ.symm)

def permuteVectorZ (τ : Equiv.Perm C) (z : VectorZ C) : VectorZ C :=
  fun A => z (A.image τ.symm)

def scaleVectorZ (n : ℕ) (z : VectorZ C) : VectorZ C :=
  fun A => (n : ℤ) * z A

def scaleVectorQ (n : ℕ) (q : Vector C) : Vector C :=
  fun A => (n : ℚ) * q A

def addBallotOnes (cand : Finset C) (v : Finset C → ℕ) (ℓ : ℕ) : Finset C → ℕ :=
  fun A => v A + ℓ * ballotVectorOne cand A

def scaleBallots (v : Finset C → ℕ) (n : ℕ) : Finset C → ℕ :=
  fun A => n * v A

def addBallots (v1 v2 : Finset C → ℕ) : Finset C → ℕ :=
  fun A => v1 A + v2 A

lemma ballotVectorOne_zero (cand : Finset C) {A : Finset C} (hA : A ∉ ballotSpaceC cand) :
    ballotVectorOne cand A = 0 := by
  simp [ballotVectorOne, hA]

lemma ballotVectorOne_pos (cand : Finset C) (hne : (ballotSpaceC cand).Nonempty) :
    ∃ A ∈ ballotSpaceC cand, 0 < ballotVectorOne cand A := by
  rcases hne with ⟨A, hA⟩
  exact ⟨A, hA, by simp [ballotVectorOne, hA]⟩

lemma addBallotOnes_zero (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0) (ℓ : ℕ) :
    ∀ A, A ∉ ballotSpaceC cand → addBallotOnes cand v ℓ A = 0 := by
  intro A hA
  simp [addBallotOnes, hzero A hA, ballotVectorOne_zero (cand := cand) hA]

lemma addBallotOnes_pos (cand : Finset C) (v : Finset C → ℕ)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) (ℓ : ℕ) :
    ∃ A ∈ ballotSpaceC cand, 0 < addBallotOnes cand v ℓ A := by
  rcases hpos with ⟨A, hA, hApos⟩
  refine ⟨A, hA, ?_⟩
  have hAone : ballotVectorOne cand A = 1 := by simp [ballotVectorOne, hA]
  simp [addBallotOnes, hAone, Nat.add_pos_left hApos]

lemma scaleBallots_zero (cand : Finset C) (v : Finset C → ℕ) (n : ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0) :
    ∀ A, A ∉ ballotSpaceC cand → scaleBallots v n A = 0 := by
  intro A hA
  simp [scaleBallots, hzero A hA]

lemma scaleBallots_pos (cand : Finset C) (v : Finset C → ℕ) (n : ℕ)
    (hn : 0 < n) (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) :
    ∃ A ∈ ballotSpaceC cand, 0 < scaleBallots v n A := by
  rcases hpos with ⟨A, hA, hApos⟩
  exact ⟨A, hA, Nat.mul_pos hn hApos⟩

lemma addBallots_zero (cand : Finset C) (v1 v2 : Finset C → ℕ)
    (hzero1 : ∀ A, A ∉ ballotSpaceC cand → v1 A = 0)
    (hzero2 : ∀ A, A ∉ ballotSpaceC cand → v2 A = 0) :
    ∀ A, A ∉ ballotSpaceC cand → addBallots v1 v2 A = 0 := by
  intro A hA
  simp [addBallots, hzero1 A hA, hzero2 A hA]

lemma addBallots_pos (cand : Finset C) (v1 v2 : Finset C → ℕ)
    (hpos1 : ∃ A ∈ ballotSpaceC cand, 0 < v1 A) :
    ∃ A ∈ ballotSpaceC cand, 0 < addBallots v1 v2 A := by
  rcases hpos1 with ⟨A, hA, hApos⟩
  have hpos : 0 < v1 A + v2 A :=
    lt_of_lt_of_le hApos (Nat.le_add_right _ _)
  exact ⟨A, hA, hpos⟩

/-- Profile with `n` copies of a fixed ballot `A`. -/
def ballotProfile (cand A : Finset C) (hA : A ∈ ballotSpaceC cand) (n : ℕ) :
    Profile (Fin n) C where
  candidates := cand
  approves := fun _ => A
  approves_subset := by
    intro _
    exact (mem_ballotSpaceC_iff.mp hA).1
  approves_nonempty := by
    intro _
    exact (mem_ballotSpaceC_iff.mp hA).2

lemma countBallot_ballotProfile (cand A B : Finset C) (hA : A ∈ ballotSpaceC cand)
    (n : ℕ) :
    countBallot (ballotProfile cand A hA n) B =
      (if B = A then n else 0) := by
  classical
  unfold countBallot ballotProfile
  by_cases hBA : B = A
  · subst hBA
    simp
  · have hfilter : (Finset.univ : Finset (Fin n)).filter (fun _ => A = B) = ∅ := by
      apply (Finset.filter_eq_empty_iff).2
      intro x hx hEq
      exact hBA hEq.symm
    simp [hBA, hfilter]

lemma profileVectorRat_ballotProfile (cand A : Finset C) (hA : A ∈ ballotSpaceC cand)
    (n : ℕ) :
    profileVectorRat (ballotProfile cand A hA n) =
      fun B => (if B = A then (n : ℚ) else 0) := by
  funext B
  simp [profileVectorRat, countBallot_ballotProfile]

lemma RatRep.exists_of_natVector_support (cand : Finset C) :
    ∀ (S : Finset (Finset C)) (v : Finset C → ℕ),
      S ⊆ ballotSpaceC cand →
      (∀ A ∈ S, 0 < v A) →
      (∀ A, A ∉ S → v A = 0) →
      S.Nonempty →
      Nonempty (RatRep.{_, 0} cand (fun A => (v A : ℚ))) := by
  classical
  intro S
  refine Finset.induction_on S ?base ?step
  · intro v _ _ _ hne
    rcases hne with ⟨A, hA⟩
    exact False.elim (by simpa using hA)
  · intro A S hA hIH v hSsub hpos hzero hne
    have hAin : A ∈ ballotSpaceC cand := hSsub (by simp [hA])
    have hApos : 0 < v A := hpos A (by simp [hA])
    by_cases hSnonempty : S.Nonempty
    · let v' : Finset C → ℕ := fun B => if B = A then 0 else v B
      have hSsub' : S ⊆ ballotSpaceC cand := by
        intro B hB
        exact hSsub (by simp [hB])
      have hpos' : ∀ B ∈ S, 0 < v' B := by
        intro B hB
        have hBA : B ≠ A := by
          intro hBA
          exact hA (by simpa [hBA] using hB)
        simp [v', hBA, hpos B (by simp [hB])]
      have hzero' : ∀ B, B ∉ S → v' B = 0 := by
        intro B hB
        by_cases hBA : B = A
        · simp [v', hBA]
        · have hBnot : B ∉ insert A S := by
            intro hB'
            rcases Finset.mem_insert.mp hB' with hBA' | hB'
            · exact hBA hBA'
            · exact hB hB'
          simp [v', hBA, hzero B hBnot]
      obtain ⟨rep'⟩ := hIH v' hSsub' hpos' hzero' hSnonempty
      let P : Profile (Fin (v A)) C := ballotProfile cand A hAin (v A)
      have hPvec :
          profileVectorRat P = fun B => (if B = A then (v A : ℚ) else 0) := by
        simpa [P] using profileVectorRat_ballotProfile (cand := cand) (A := A)
          (hA := hAin) (n := v A)
      let repA : RatRep.{_, 0} cand (fun B => if B = A then (v A : ℚ) else 0) :=
        { rep := (RatRep.ofProfile P).rep
          candidates_eq := by
            simpa [P, RatRep.ofProfile, ballotProfile] using (RatRep.ofProfile P).candidates_eq
          vector_eq := hPvec }
      let repSum : RatRep.{_, 0} cand
          ((fun B => if B = A then (v A : ℚ) else 0) + fun B => (v' B : ℚ)) :=
        RatRep.sum repA rep'
      have hsum :
          ((fun B => if B = A then (v A : ℚ) else 0) + fun B => (v' B : ℚ)) =
            (fun B => (v B : ℚ)) := by
        funext B
        by_cases hBA : B = A
        · subst hBA
          simp [v']
        · simp [v', hBA]
      exact ⟨hsum ▸ repSum⟩
    · have hSempty : S = ∅ := by
        exact Finset.not_nonempty_iff_eq_empty.mp hSnonempty
      let P : Profile (Fin (v A)) C := ballotProfile cand A hAin (v A)
      have hPvec :
          profileVectorRat P = fun B => (if B = A then (v A : ℚ) else 0) := by
        simpa [P] using profileVectorRat_ballotProfile (cand := cand) (A := A)
          (hA := hAin) (n := v A)
      let repA : RatRep.{_, 0} cand (fun B => if B = A then (v A : ℚ) else 0) :=
        { rep := (RatRep.ofProfile P).rep
          candidates_eq := by
            simpa [P, RatRep.ofProfile, ballotProfile] using (RatRep.ofProfile P).candidates_eq
          vector_eq := hPvec }
      have hEq :
          (fun B => if B = A then (v A : ℚ) else 0) = (fun B => (v B : ℚ)) := by
        funext B
        by_cases hBA : B = A
        · subst hBA
          simp
        · have hBnot : B ∉ insert A S := by
            intro hB'
            rcases Finset.mem_insert.mp hB' with hBA' | hB'
            · exact hBA hBA'
            · simpa [hSempty] using hB'
          have hzeroB : v B = 0 := hzero B hBnot
          simp [hBA, hzeroB]
      exact ⟨hEq ▸ repA⟩

lemma RatRep.exists_of_natVector (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) :
    Nonempty (RatRep.{_, 0} cand (fun A => (v A : ℚ))) := by
  classical
  let S : Finset (Finset C) := (ballotSpaceC cand).filter (fun A => 0 < v A)
  have hSsub : S ⊆ ballotSpaceC cand := by
    intro A hA
    exact (Finset.mem_filter.mp hA).1
  have hpos' : ∀ A ∈ S, 0 < v A := by
    intro A hA
    exact (Finset.mem_filter.mp hA).2
  have hzero' : ∀ A, A ∉ S → v A = 0 := by
    intro A hA
    by_cases hA' : A ∈ ballotSpaceC cand
    · have hposA : ¬ 0 < v A := by
        intro hposA
        exact hA (Finset.mem_filter.mpr ⟨hA', hposA⟩)
      exact Nat.eq_zero_of_not_pos hposA
    · exact hzero A hA'
  have hne : S.Nonempty := by
    rcases hpos with ⟨A, hA, hApos⟩
    exact ⟨A, Finset.mem_filter.mpr ⟨hA, hApos⟩⟩
  exact RatRep.exists_of_natVector_support (cand := cand) S v hSsub hpos' hzero' hne

noncomputable def natRatRep (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) :
    RatRep.{_, 0} cand (fun A => (v A : ℚ)) :=
  Classical.choice (RatRep.exists_of_natVector (cand := cand) (v := v) hzero hpos)

def RatRep.ulift0 {cand : Finset C} {q : Vector C}
    (rep : RatRep.{_, 0} cand q) : RatRep.{_, u} cand q where
  rep :=
    { V := ULift.{u, 0} rep.rep.V
      instFintype := inferInstance
      instDecidableEq := inferInstance
      profile := Profile.relabelVoters
        (Equiv.ulift.symm : rep.rep.V ≃ ULift.{u, 0} rep.rep.V)
        rep.rep.profile }
  candidates_eq := by simpa [Profile.relabelVoters] using rep.candidates_eq
  vector_eq := by
    exact (profileVectorRat_relabelVoters
      (e := (Equiv.ulift.symm : rep.rep.V ≃ ULift.{u, 0} rep.rep.V))
      (P := rep.rep.profile)).trans rep.vector_eq

noncomputable def natRatRepU (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) :
    RatRep.{_, u} cand (fun A => (v A : ℚ)) :=
  RatRep.ulift0 (natRatRep cand v hzero hpos)

noncomputable def gNatExt (f : Rule.{u} C) (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) : Finset (Finset C) :=
  gHat f cand (fun A => (v A : ℚ)) (natRatRepU cand v hzero hpos)

lemma gNatExt_nonempty (f : Rule.{u} C) (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) (k : ℕ) (hwf : Rule.WellFormed f k) :
    (gNatExt f cand v hzero hpos).Nonempty := by
  simpa [gNatExt] using
    gHat_nonempty (f := f) (cand := cand) (q := fun A => (v A : ℚ))
      (rep := natRatRepU cand v hzero hpos) (k := k) hwf

lemma gNatExt_eq_of_rep (f : Rule.{u} C) (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A)
    (rep : RatRep.{_, u} cand (fun A => (v A : ℚ)))
    (hbc : Rule.BallotCountInvariant f cand) :
    gNatExt f cand v hzero hpos = gHat f cand (fun A => (v A : ℚ)) rep := by
  exact gHat_eq_of_rep (f := f) (cand := cand) (q := fun A => (v A : ℚ))
    (rep1 := natRatRepU cand v hzero hpos) (rep2 := rep) hbc

lemma gNatExt_eq_of_witnesses (f : Rule.{u} C) (cand : Finset C) (v : Finset C → ℕ)
    (hzero1 : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos1 : ∃ A ∈ ballotSpaceC cand, 0 < v A)
    (hzero2 : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos2 : ∃ A ∈ ballotSpaceC cand, 0 < v A)
    (hbc : Rule.BallotCountInvariant f cand) :
    gNatExt f cand v hzero1 hpos1 = gNatExt f cand v hzero2 hpos2 := by
  let rep2 : RatRep.{_, u} cand (fun A => (v A : ℚ)) := natRatRepU cand v hzero2 hpos2
  have hEq1 :
      gNatExt f cand v hzero1 hpos1 =
        gHat f cand (fun A => (v A : ℚ)) rep2 :=
    gNatExt_eq_of_rep (f := f) (cand := cand) (v := v) (hzero := hzero1) (hpos := hpos1)
      (rep := rep2) hbc
  have hEq2 :
      gNatExt f cand v hzero2 hpos2 =
        gHat f cand (fun A => (v A : ℚ)) rep2 :=
    gNatExt_eq_of_rep (f := f) (cand := cand) (v := v) (hzero := hzero2) (hpos := hpos2)
      (rep := rep2) hbc
  calc
    gNatExt f cand v hzero1 hpos1 =
        gHat f cand (fun A => (v A : ℚ)) rep2 := hEq1
    _ = gNatExt f cand v hzero2 hpos2 := by
        simpa using hEq2.symm

lemma gNatExt_consistent (f : Rule.{u} C) (cand : Finset C)
    (v1 v2 : Finset C → ℕ)
    (hzero1 : ∀ A, A ∉ ballotSpaceC cand → v1 A = 0)
    (hpos1 : ∃ A ∈ ballotSpaceC cand, 0 < v1 A)
    (hzero2 : ∀ A, A ∉ ballotSpaceC cand → v2 A = 0)
    (hpos2 : ∃ A ∈ ballotSpaceC cand, 0 < v2 A)
    (hcons : Rule.Consistent f) (hbc : Rule.BallotCountInvariant f cand)
    (hinter :
      (gNatExt f cand v1 hzero1 hpos1 ∩ gNatExt f cand v2 hzero2 hpos2).Nonempty) :
    gNatExt f cand (addBallots v1 v2)
        (addBallots_zero cand v1 v2 hzero1 hzero2)
        (addBallots_pos cand v1 v2 hpos1) =
      gNatExt f cand v1 hzero1 hpos1 ∩ gNatExt f cand v2 hzero2 hpos2 := by
  let rep1 : RatRep.{_, u} cand (fun A => (v1 A : ℚ)) := natRatRepU cand v1 hzero1 hpos1
  let rep2 : RatRep.{_, u} cand (fun A => (v2 A : ℚ)) := natRatRepU cand v2 hzero2 hpos2
  let repSum : RatRep.{_, u} cand
      ((fun A => (v1 A : ℚ)) + fun A => (v2 A : ℚ)) :=
    RatRep.sum rep1 rep2
  have hinter' :
      (gHat f cand (fun A => (v1 A : ℚ)) rep1 ∩
        gHat f cand (fun A => (v2 A : ℚ)) rep2).Nonempty := by
    simpa [gNatExt, rep1, rep2] using hinter
  have hsum :
      gHat f cand ((fun A => (v1 A : ℚ)) + fun A => (v2 A : ℚ)) repSum =
        gHat f cand (fun A => (v1 A : ℚ)) rep1 ∩
          gHat f cand (fun A => (v2 A : ℚ)) rep2 := by
    exact @gHat_consistent.{_, u, u} C _ f hcons cand
      (fun A => (v1 A : ℚ)) (fun A => (v2 A : ℚ)) rep1 rep2 hinter'
  let repSumAdd : RatRep.{_, u} cand (fun A => ((addBallots v1 v2 A : ℕ) : ℚ)) :=
    { rep := repSum.rep
      candidates_eq := repSum.candidates_eq
      vector_eq := by
        calc
          profileVectorRat repSum.rep.profile =
              ((fun A => (v1 A : ℚ)) + fun A => (v2 A : ℚ)) := repSum.vector_eq
          _ = (fun A => ((addBallots v1 v2 A : ℕ) : ℚ)) := by
              funext A
              simp [addBallots] }
  have hleft :
      gNatExt f cand (addBallots v1 v2)
          (addBallots_zero cand v1 v2 hzero1 hzero2)
          (addBallots_pos cand v1 v2 hpos1) =
        gHat f cand (fun A => ((addBallots v1 v2 A : ℕ) : ℚ)) repSumAdd :=
    gNatExt_eq_of_rep (f := f) (cand := cand) (v := addBallots v1 v2)
      (hzero := addBallots_zero cand v1 v2 hzero1 hzero2)
      (hpos := addBallots_pos cand v1 v2 hpos1) (rep := repSumAdd) hbc
  have hsumAdd :
      gHat f cand (fun A => ((addBallots v1 v2 A : ℕ) : ℚ)) repSumAdd =
        gHat f cand (fun A => (v1 A : ℚ)) rep1 ∩
          gHat f cand (fun A => (v2 A : ℚ)) rep2 := by
    simpa [gHat, gRat, repSumAdd] using hsum
  calc
    gNatExt f cand (addBallots v1 v2)
        (addBallots_zero cand v1 v2 hzero1 hzero2)
        (addBallots_pos cand v1 v2 hpos1) =
      gHat f cand (fun A => ((addBallots v1 v2 A : ℕ) : ℚ)) repSumAdd := hleft
    _ = gHat f cand (fun A => (v1 A : ℚ)) rep1 ∩
          gHat f cand (fun A => (v2 A : ℚ)) rep2 := hsumAdd
    _ = gNatExt f cand v1 hzero1 hpos1 ∩ gNatExt f cand v2 hzero2 hpos2 := by
          simp [gNatExt, rep1, rep2]

omit [DecidableEq C] in
lemma scaleBallots_succ (v : Finset C → ℕ) (n : ℕ) :
    scaleBallots v (n + 1) = addBallots (scaleBallots v n) v := by
  funext A
  simp [scaleBallots, addBallots, Nat.succ_mul]

lemma gNatExt_natScale (f : Rule.{u} C) (cand : Finset C) (k : ℕ)
    (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A)
    (n : ℕ) (hn : 0 < n)
    (hcons : Rule.Consistent f)
    (hbc : Rule.BallotCountInvariant f cand)
    (hwf : Rule.WellFormed f k) :
    gNatExt f cand (scaleBallots v n)
        (scaleBallots_zero cand v n hzero)
        (scaleBallots_pos cand v n hn hpos) =
      gNatExt f cand v hzero hpos := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  induction m with
  | zero =>
      have hscale1 : scaleBallots v 1 = v := by
        funext A
        simp [scaleBallots]
      have hpos1 : ∃ A ∈ ballotSpaceC cand, 0 < scaleBallots v 1 A :=
        scaleBallots_pos cand v 1 (by decide) hpos
      have hzero1 : ∀ A, A ∉ ballotSpaceC cand → scaleBallots v 1 A = 0 :=
        scaleBallots_zero cand v 1 hzero
      have hEqWitness :
          gNatExt f cand v
              (by
                intro A hA
                simpa [hscale1] using hzero1 A hA)
              (by
                simpa [hscale1] using hpos1) =
            gNatExt f cand v hzero hpos :=
        gNatExt_eq_of_witnesses (f := f) (cand := cand) (v := v)
          (hzero1 := by
            intro A hA
            simpa [hscale1] using hzero1 A hA)
          (hpos1 := by
            simpa [hscale1] using hpos1)
          (hzero2 := hzero) (hpos2 := hpos) hbc
      simpa [hscale1] using hEqWitness
  | succ m ih =>
      have hzeroScale : ∀ A, A ∉ ballotSpaceC cand → scaleBallots v (m + 1) A = 0 :=
        scaleBallots_zero cand v (m + 1) hzero
      have hposScale : ∃ A ∈ ballotSpaceC cand, 0 < scaleBallots v (m + 1) A :=
        scaleBallots_pos cand v (m + 1) (Nat.succ_pos _) hpos
      have hneBase : (gNatExt f cand v hzero hpos).Nonempty :=
        gNatExt_nonempty (f := f) (cand := cand) (v := v) (hzero := hzero) (hpos := hpos)
          (k := k) hwf
      rcases hneBase with ⟨W, hW⟩
      have hWscale : W ∈ gNatExt f cand (scaleBallots v (m + 1)) hzeroScale hposScale := by
        simpa [ih] using hW
      have hinter :
          (gNatExt f cand (scaleBallots v (m + 1)) hzeroScale hposScale ∩
            gNatExt f cand v hzero hpos).Nonempty := by
        exact ⟨W, Finset.mem_inter.mpr ⟨hWscale, hW⟩⟩
      have hConsAdd :
          gNatExt f cand (addBallots (scaleBallots v (m + 1)) v)
              (addBallots_zero cand (scaleBallots v (m + 1)) v hzeroScale hzero)
              (addBallots_pos cand (scaleBallots v (m + 1)) v hposScale) =
            gNatExt f cand (scaleBallots v (m + 1)) hzeroScale hposScale ∩
              gNatExt f cand v hzero hpos :=
        gNatExt_consistent (f := f) (cand := cand)
          (v1 := scaleBallots v (m + 1)) (v2 := v)
          (hzero1 := hzeroScale) (hpos1 := hposScale)
          (hzero2 := hzero) (hpos2 := hpos)
          (hcons := hcons) (hbc := hbc) hinter
      have hInterEq :
          gNatExt f cand (scaleBallots v (m + 1)) hzeroScale hposScale ∩
              gNatExt f cand v hzero hpos =
            gNatExt f cand v hzero hpos := by
        ext W'
        constructor
        · intro hW'
          exact (Finset.mem_inter.mp hW').2
        · intro hW'
          refine Finset.mem_inter.mpr ?_
          exact ⟨by simpa [ih] using hW', hW'⟩
      have hAddEqBase :
          gNatExt f cand (addBallots (scaleBallots v (m + 1)) v)
              (addBallots_zero cand (scaleBallots v (m + 1)) v hzeroScale hzero)
              (addBallots_pos cand (scaleBallots v (m + 1)) v hposScale) =
            gNatExt f cand v hzero hpos := by
        simpa [hInterEq] using hConsAdd
      have hScaleSucc :
          scaleBallots v (m + 2) = addBallots (scaleBallots v (m + 1)) v := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          scaleBallots_succ (v := v) (n := m + 1)
      have hzeroScaleSucc :
          ∀ A, A ∉ ballotSpaceC cand → scaleBallots v (m + 2) A = 0 :=
        scaleBallots_zero cand v (m + 2) hzero
      have hposScaleSucc :
          ∃ A ∈ ballotSpaceC cand, 0 < scaleBallots v (m + 2) A :=
        scaleBallots_pos cand v (m + 2) (Nat.succ_pos _) hpos
      have hzeroFromAdd :
          ∀ A, A ∉ ballotSpaceC cand → scaleBallots v (m + 2) A = 0 := by
        intro A hA
        simpa [hScaleSucc] using
          (addBallots_zero cand (scaleBallots v (m + 1)) v hzeroScale hzero A hA)
      have hposFromAdd :
          ∃ A ∈ ballotSpaceC cand, 0 < scaleBallots v (m + 2) A := by
        simpa [hScaleSucc] using
          (addBallots_pos cand (scaleBallots v (m + 1)) v hposScale)
      have hScaleEqWitness :
          gNatExt f cand (scaleBallots v (m + 2)) hzeroScaleSucc hposScaleSucc =
            gNatExt f cand (scaleBallots v (m + 2)) hzeroFromAdd hposFromAdd :=
        gNatExt_eq_of_witnesses (f := f) (cand := cand) (v := scaleBallots v (m + 2))
          (hzero1 := hzeroScaleSucc) (hpos1 := hposScaleSucc)
          (hzero2 := hzeroFromAdd) (hpos2 := hposFromAdd) hbc
      have hAddAsScale :
          gNatExt f cand (scaleBallots v (m + 2)) hzeroFromAdd hposFromAdd =
            gNatExt f cand v hzero hpos := by
        simpa [hScaleSucc] using hAddEqBase
      exact hScaleEqWitness.trans hAddAsScale

lemma ballotVectorOneZ_perm (cand : Finset C) (τ : Equiv.Perm C) :
    permuteVectorZ τ (ballotVectorOneZ cand) = ballotVectorOneZ (cand.image τ) := by
  funext A
  have hiff := mem_ballotSpaceC_iff_image_perm (cand := cand) (A := A) (τ := τ)
  by_cases hA : A ∈ ballotSpaceC (cand.image τ)
  · have hA' : A.image τ.symm ∈ ballotSpaceC cand := (hiff.mp hA)
    simp [ballotVectorOneZ, ballotVectorOne, permuteVectorZ, hA, hA']
  · have hA' : A.image τ.symm ∉ ballotSpaceC cand := by
      intro hA'
      exact hA (hiff.mpr hA')
    simp [ballotVectorOneZ, ballotVectorOne, permuteVectorZ, hA, hA']

lemma permuteVectorNat_zero (cand : Finset C) (τ : Equiv.Perm C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0) :
    ∀ A, A ∉ ballotSpaceC (cand.image τ) → permuteVectorNat τ v A = 0 := by
  intro A hA
  have hA' : A.image τ.symm ∉ ballotSpaceC cand := by
    intro hA'
    exact hA ((mem_ballotSpaceC_iff_image_perm (cand := cand) (A := A) (τ := τ)).2 hA')
  simpa [permuteVectorNat] using hzero (A := A.image τ.symm) hA'

lemma permuteVectorNat_pos (cand : Finset C) (τ : Equiv.Perm C) (v : Finset C → ℕ)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) :
    ∃ A ∈ ballotSpaceC (cand.image τ), 0 < permuteVectorNat τ v A := by
  rcases hpos with ⟨A, hA, hApos⟩
  refine ⟨A.image τ, ?_, ?_⟩
  · have hA' : (A.image τ).image τ.symm ∈ ballotSpaceC cand := by
      simpa [Finset.image_image, Function.comp] using hA
    exact (mem_ballotSpaceC_iff_image_perm (cand := cand) (A := A.image τ) (τ := τ)).2 hA'
  · have hA' : (A.image τ).image τ.symm = A := by
      simpa [Finset.image_image, Function.comp]
    simpa [permuteVectorNat, hA'] using hApos

lemma ballotVectorOneQ_perm (cand : Finset C) (τ : Equiv.Perm C) :
    permuteVector τ (ballotVectorOneQ cand) = ballotVectorOneQ (cand.image τ) := by
  funext A
  have hiff := mem_ballotSpaceC_iff_image_perm (cand := cand) (A := A) (τ := τ)
  by_cases hA : A ∈ ballotSpaceC (cand.image τ)
  · have hA' : A.image τ.symm ∈ ballotSpaceC cand := hiff.mp hA
    simp [permuteVector, ballotVectorOneQ, ballotVectorOne, hA, hA']
  · have hA' : A.image τ.symm ∉ ballotSpaceC cand := by
      intro hA'
      exact hA (hiff.mpr hA')
    simp [permuteVector, ballotVectorOneQ, ballotVectorOne, hA, hA']

lemma gNatExt_committee (f : Rule.{u} C) (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) (k : ℕ) (hwf : Rule.WellFormed f k)
    {W : Finset C} (hW : W ∈ gNatExt f cand v hzero hpos) :
    W ⊆ cand ∧ W.card = k := by
  let rep : RatRep.{_, u} cand (fun A => (v A : ℚ)) := natRatRepU cand v hzero hpos
  have hW' : W ∈ gHat f cand (fun A => (v A : ℚ)) rep := by
    simpa [gNatExt, rep] using hW
  have hW'' : W ∈ f rep.rep.profile := by
    simpa [gHat, gRat] using hW'
  have hcomm := (hwf rep.rep.profile).2 W hW''
  rcases hcomm with ⟨hsub, hcard⟩
  refine ⟨?_, hcard⟩
  simpa [IsCommittee, rep.candidates_eq] using hsub

lemma gNatExt_ballotVectorOne_all (f : Rule.{u} C) (cand : Finset C) (k : ℕ)
    (hne : (ballotSpaceC cand).Nonempty) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gNatExt f cand (ballotVectorOne cand)
        (by
          intro A hA
          exact ballotVectorOne_zero (cand := cand) hA)
        (ballotVectorOne_pos (cand := cand) hne) =
      cand.powerset.filter (fun W => W.card = k) := by
  classical
  have hzeroOne : ∀ A, A ∉ ballotSpaceC cand → ballotVectorOne cand A = 0 := by
    intro A hA
    exact ballotVectorOne_zero (cand := cand) hA
  let repOne : RatRep.{_, u} cand (fun A => (ballotVectorOne cand A : ℚ)) :=
    natRatRepU cand (ballotVectorOne cand)
      hzeroOne
      (ballotVectorOne_pos (cand := cand) hne)
  let P1 : Profile repOne.rep.V C := repOne.rep.profile
  have hP1cand : P1.candidates = cand := repOne.candidates_eq
  have hP1vec : profileVectorRat P1 = ballotVectorOneQ cand := by
    funext A
    simpa [P1, ballotVectorOneQ] using congrFun repOne.vector_eq A
  ext W
  constructor
  · intro hW
    have hcomm :=
      gNatExt_committee (f := f) (cand := cand) (v := ballotVectorOne cand)
        (hzero := hzeroOne)
        (hpos := ballotVectorOne_pos (cand := cand) hne)
        (k := k) (hwf := hwf) hW
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hcomm.1, hcomm.2⟩
  · intro hW
    rcases Finset.mem_filter.mp hW with ⟨hWsubPow, hWcard⟩
    have hWsub : W ⊆ cand := Finset.mem_powerset.mp hWsubPow
    rcases (hwf P1).1 with ⟨W0, hW0⟩
    rcases (hwf P1).2 W0 hW0 with ⟨hW0subP, hW0card⟩
    have hW0sub : W0 ⊆ cand := by
      simpa [IsCommittee, hP1cand] using hW0subP
    have hcard : W0.card = W.card := by
      calc
        W0.card = k := hW0card
        _ = W.card := hWcard.symm
    rcases exists_perm_map_committee cand W0 W hW0sub hWsub hcard with
      ⟨τ, hτW, hCand⟩
    have hWperm : permuteCommittee τ W0 ∈ f (Profile.permuteCandidates τ P1) := by
      have hmem : permuteCommittee τ W0 ∈ permuteCommittees τ (f P1) :=
        Finset.mem_image_of_mem _ hW0
      simpa [hneu P1 τ] using hmem
    have hpermCand : (Profile.permuteCandidates τ P1).candidates = cand := by
      simpa [Profile.permuteCandidates, hP1cand] using hCand
    have hpermVec : profileVectorRat (Profile.permuteCandidates τ P1) = profileVectorRat P1 := by
      calc
        profileVectorRat (Profile.permuteCandidates τ P1)
            = permuteVector τ (profileVectorRat P1) := by
                funext A
                simp [permuteVector, profileVectorRat_permuteCandidates]
        _ = permuteVector τ (ballotVectorOneQ cand) := by simpa [hP1vec]
        _ = ballotVectorOneQ (cand.image τ) := ballotVectorOneQ_perm (cand := cand) (τ := τ)
        _ = ballotVectorOneQ cand := by simpa [hCand]
        _ = profileVectorRat P1 := by simpa [hP1vec]
    have hEqf : f (Profile.permuteCandidates τ P1) = f P1 :=
      hbc (Profile.permuteCandidates τ P1) P1 hpermCand hP1cand hpermVec
    have hWperm' : permuteCommittee τ W0 ∈ f P1 := by
      simpa [hEqf] using hWperm
    have hW' : W ∈ f P1 := by
      simpa [hτW] using hWperm'
    simpa [gNatExt, gHat, gRat, repOne, P1] using hW'

lemma gNatExt_addBallotOnes (f : Rule.{u} C) (cand : Finset C) (k : ℕ)
    (hne : (ballotSpaceC cand).Nonempty) (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (v : Finset C → ℕ) (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) (ℓ : ℕ) :
    gNatExt f cand (addBallotOnes cand v ℓ)
        (addBallotOnes_zero cand v hzero ℓ)
        (addBallotOnes_pos cand v hpos ℓ) =
      gNatExt f cand v hzero hpos := by
  classical
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hAdd0 : addBallotOnes cand v 0 = v := by
      funext A
      simp [addBallotOnes]
    have hzero0 :
        ∀ A, A ∉ ballotSpaceC cand → v A = 0 := by
      intro A hA
      simpa [hAdd0] using (addBallotOnes_zero cand v hzero 0 A hA)
    have hpos0 :
        ∃ A ∈ ballotSpaceC cand, 0 < v A := by
      simpa [hAdd0] using (addBallotOnes_pos cand v hpos 0)
    have hEqWit :
        gNatExt f cand v hzero0 hpos0 = gNatExt f cand v hzero hpos :=
      gNatExt_eq_of_witnesses (f := f) (cand := cand) (v := v)
        (hzero1 := hzero0) (hpos1 := hpos0) (hzero2 := hzero) (hpos2 := hpos) hbc
    simpa [hAdd0] using hEqWit
  · have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    let oneV : Finset C → ℕ := ballotVectorOne cand
    have hzeroOne : ∀ A, A ∉ ballotSpaceC cand → oneV A = 0 :=
      by
        intro A hA
        exact ballotVectorOne_zero (cand := cand) hA
    have hposOne : ∃ A ∈ ballotSpaceC cand, 0 < oneV A :=
      ballotVectorOne_pos (cand := cand) hne
    have hzeroScaled : ∀ A, A ∉ ballotSpaceC cand → scaleBallots oneV ℓ A = 0 :=
      scaleBallots_zero cand oneV ℓ hzeroOne
    have hposScaled : ∃ A ∈ ballotSpaceC cand, 0 < scaleBallots oneV ℓ A :=
      scaleBallots_pos cand oneV ℓ hℓpos hposOne
    have hscaleOne :
        gNatExt f cand (scaleBallots oneV ℓ) hzeroScaled hposScaled =
          gNatExt f cand oneV hzeroOne hposOne :=
      gNatExt_natScale (f := f) (cand := cand) (k := k)
        (v := oneV) (hzero := hzeroOne) (hpos := hposOne)
        (n := ℓ) (hn := hℓpos) (hcons := hcons) (hbc := hbc) (hwf := hwf)
    have honeAll :
        gNatExt f cand oneV hzeroOne hposOne =
          cand.powerset.filter (fun W => W.card = k) :=
      gNatExt_ballotVectorOne_all (f := f) (cand := cand) (k := k) (hne := hne)
        (hneu := hneu) (hbc := hbc) (hwf := hwf)
    have hscaledAll :
        gNatExt f cand (scaleBallots oneV ℓ) hzeroScaled hposScaled =
          cand.powerset.filter (fun W => W.card = k) := by
      simpa [hscaleOne] using honeAll
    have hneV : (gNatExt f cand v hzero hpos).Nonempty :=
      gNatExt_nonempty (f := f) (cand := cand) (v := v) (hzero := hzero)
        (hpos := hpos) (k := k) hwf
    rcases hneV with ⟨W0, hW0⟩
    have hW0comm :
        W0 ⊆ cand ∧ W0.card = k :=
      gNatExt_committee (f := f) (cand := cand) (v := v) (hzero := hzero) (hpos := hpos)
        (k := k) (hwf := hwf) hW0
    have hW0scaled : W0 ∈ gNatExt f cand (scaleBallots oneV ℓ) hzeroScaled hposScaled := by
      have hW0comm' : W0 ∈ cand.powerset.filter (fun W => W.card = k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW0comm.1, hW0comm.2⟩
      simpa [hscaledAll] using hW0comm'
    have hinter :
        (gNatExt f cand v hzero hpos ∩
          gNatExt f cand (scaleBallots oneV ℓ) hzeroScaled hposScaled).Nonempty := by
      exact ⟨W0, Finset.mem_inter.mpr ⟨hW0, hW0scaled⟩⟩
    have hconsAdd :
        gNatExt f cand (addBallots v (scaleBallots oneV ℓ))
            (addBallots_zero cand v (scaleBallots oneV ℓ) hzero hzeroScaled)
            (addBallots_pos cand v (scaleBallots oneV ℓ) hpos) =
          gNatExt f cand v hzero hpos ∩
            gNatExt f cand (scaleBallots oneV ℓ) hzeroScaled hposScaled :=
      gNatExt_consistent (f := f) (cand := cand)
        (v1 := v) (v2 := scaleBallots oneV ℓ)
        (hzero1 := hzero) (hpos1 := hpos)
        (hzero2 := hzeroScaled) (hpos2 := hposScaled)
        (hcons := hcons) (hbc := hbc) hinter
    have hInterEq :
        gNatExt f cand v hzero hpos ∩
            gNatExt f cand (scaleBallots oneV ℓ) hzeroScaled hposScaled =
          gNatExt f cand v hzero hpos := by
      ext W
      constructor
      · intro hW
        exact (Finset.mem_inter.mp hW).1
      · intro hW
        have hWcomm :
            W ⊆ cand ∧ W.card = k :=
          gNatExt_committee (f := f) (cand := cand) (v := v) (hzero := hzero) (hpos := hpos)
            (k := k) (hwf := hwf) hW
        have hWcomm' : W ∈ cand.powerset.filter (fun W => W.card = k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWcomm.1, hWcomm.2⟩
        have hWscaled : W ∈ gNatExt f cand (scaleBallots oneV ℓ) hzeroScaled hposScaled := by
          simpa [hscaledAll] using hWcomm'
        exact Finset.mem_inter.mpr ⟨hW, hWscaled⟩
    have hAddEqBase :
        gNatExt f cand (addBallots v (scaleBallots oneV ℓ))
            (addBallots_zero cand v (scaleBallots oneV ℓ) hzero hzeroScaled)
            (addBallots_pos cand v (scaleBallots oneV ℓ) hpos) =
          gNatExt f cand v hzero hpos := by
      simpa [hInterEq] using hconsAdd
    have hAddVec : addBallots v (scaleBallots oneV ℓ) = addBallotOnes cand v ℓ := by
      funext A
      simp [addBallots, addBallotOnes, scaleBallots, oneV]
    have hzeroFromAdd :
        ∀ A, A ∉ ballotSpaceC cand → addBallotOnes cand v ℓ A = 0 := by
      intro A hA
      simpa [hAddVec] using
        (addBallots_zero cand v (scaleBallots oneV ℓ) hzero hzeroScaled A hA)
    have hposFromAdd :
        ∃ A ∈ ballotSpaceC cand, 0 < addBallotOnes cand v ℓ A := by
      simpa [hAddVec] using (addBallots_pos cand v (scaleBallots oneV ℓ) hpos)
    have hAddEqWitness :
        gNatExt f cand (addBallotOnes cand v ℓ)
            (addBallotOnes_zero cand v hzero ℓ)
            (addBallotOnes_pos cand v hpos ℓ) =
          gNatExt f cand (addBallotOnes cand v ℓ) hzeroFromAdd hposFromAdd :=
      gNatExt_eq_of_witnesses (f := f) (cand := cand) (v := addBallotOnes cand v ℓ)
        (hzero1 := addBallotOnes_zero cand v hzero ℓ)
        (hpos1 := addBallotOnes_pos cand v hpos ℓ)
        (hzero2 := hzeroFromAdd) (hpos2 := hposFromAdd) hbc
    have hAddAsAddBallots :
        gNatExt f cand (addBallotOnes cand v ℓ) hzeroFromAdd hposFromAdd =
          gNatExt f cand v hzero hpos := by
      simpa [hAddVec] using hAddEqBase
    exact hAddEqWitness.trans hAddAsAddBallots

lemma gNatExt_neutral (f : Rule.{u} C) (cand : Finset C)
    (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A)
    (τ : Equiv.Perm C)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) :
    gNatExt f (cand.image τ) (permuteVectorNat τ v)
        (permuteVectorNat_zero cand τ v hzero)
        (permuteVectorNat_pos cand τ v hpos) =
      permuteCommittees τ (gNatExt f cand v hzero hpos) := by
  let rep : RatRep.{_, u} cand (fun A => (v A : ℚ)) := natRatRepU cand v hzero hpos
  have hbcImg : Rule.BallotCountInvariant f (cand.image τ) :=
    Rule.BallotCountInvariant.image (f := f) (cand := cand) (τ := τ) hbc hneu
  have hpermVec :
      permuteVector τ (fun A => (v A : ℚ)) =
        (fun A => ((permuteVectorNat τ v A : ℕ) : ℚ)) := by
    funext A
    simp [permuteVector, permuteVectorNat]
  let repPerm : RatRep.{_, u} (cand.image τ) (fun A => ((permuteVectorNat τ v A : ℕ) : ℚ)) :=
    { rep := (RatRep.permute τ rep).rep
      candidates_eq := (RatRep.permute τ rep).candidates_eq
      vector_eq := (RatRep.permute τ rep).vector_eq.trans hpermVec }
  have hleft :
      gNatExt f (cand.image τ) (permuteVectorNat τ v)
          (permuteVectorNat_zero cand τ v hzero)
          (permuteVectorNat_pos cand τ v hpos) =
        gHat f (cand.image τ) (fun A => ((permuteVectorNat τ v A : ℕ) : ℚ)) repPerm :=
    gNatExt_eq_of_rep (f := f) (cand := cand.image τ) (v := permuteVectorNat τ v)
      (hzero := permuteVectorNat_zero cand τ v hzero)
      (hpos := permuteVectorNat_pos cand τ v hpos) (rep := repPerm) hbcImg
  have hneuEq :
      gHat f (cand.image τ) (fun A => ((permuteVectorNat τ v A : ℕ) : ℚ)) repPerm =
        permuteCommittees τ (gHat f cand (fun A => (v A : ℚ)) rep) := by
    simpa [gHat, gRat, repPerm] using
      (gHat_neutral (f := f) (hneu := hneu) (cand := cand)
        (q := fun A => (v A : ℚ)) (rep := rep) (τ := τ))
  calc
    gNatExt f (cand.image τ) (permuteVectorNat τ v)
        (permuteVectorNat_zero cand τ v hzero)
        (permuteVectorNat_pos cand τ v hpos) =
      gHat f (cand.image τ) (fun A => ((permuteVectorNat τ v A : ℕ) : ℚ)) repPerm := hleft
    _ = permuteCommittees τ (gHat f cand (fun A => (v A : ℚ)) rep) := hneuEq
    _ = permuteCommittees τ (gNatExt f cand v hzero hpos) := by
          simp [gNatExt, rep]

structure IntRepExt (cand : Finset C) (z : VectorZ C) where
  v : Finset C → ℕ
  ℓ : ℕ
  hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0
  hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A
  eqn : z = fun A => (v A : ℤ) - (ℓ : ℤ) * ballotVectorOneZ cand A

def IntRepExt.permute (cand : Finset C) (τ : Equiv.Perm C) {z : VectorZ C}
    (rep : IntRepExt cand z) : IntRepExt (cand.image τ) (permuteVectorZ τ z) := by
  classical
  rcases rep with ⟨v, ℓ, hzero, hpos, hEq⟩
  refine ⟨permuteVectorNat τ v, ℓ,
    permuteVectorNat_zero (cand := cand) (τ := τ) (v := v) hzero,
    permuteVectorNat_pos (cand := cand) (τ := τ) (v := v) hpos, ?_⟩
  funext A
  have hEqA := congrArg (fun f => f (A.image τ.symm)) hEq
  have hOne :
      ballotVectorOneZ cand (A.image τ.symm) =
        ballotVectorOneZ (cand.image τ) A := by
    have hperm := ballotVectorOneZ_perm (cand := cand) (τ := τ)
    simpa [permuteVectorZ] using congrArg (fun f => f A) hperm
  simpa [permuteVectorZ, permuteVectorNat, hOne] using hEqA

lemma IntRepExt.exists_of_support (cand : Finset C) (z : VectorZ C)
    (hzero : IsBallotVector cand z) (hne : (ballotSpaceC cand).Nonempty) :
    Nonempty (IntRepExt cand z) := by
  classical
  let s := ballotSpaceC cand
  let s' := s.image (fun A => Int.toNat (-z A))
  have hs'ne : s'.Nonempty := by
    rcases hne with ⟨A, hA⟩
    exact ⟨Int.toNat (-z A), Finset.mem_image_of_mem _ hA⟩
  let m : ℕ := s'.max' hs'ne
  let ℓ : ℕ := m + 1
  let v : Finset C → ℕ := fun A => if hA : A ∈ s then Int.toNat (z A + (ℓ : ℤ)) else 0
  have hzero' : ∀ A, A ∉ s → v A = 0 := by
    intro A hA
    simp [v, hA]
  have hle_m : ∀ A ∈ s, -z A ≤ (m : ℤ) := by
    intro A hA
    have hmem : Int.toNat (-z A) ∈ s' := Finset.mem_image_of_mem _ hA
    have hleNat : Int.toNat (-z A) ≤ m := by
      have h := s'.le_max' (Int.toNat (-z A)) hmem
      simpa [m] using h
    have hleInt : (Int.toNat (-z A) : ℤ) ≤ m := (Int.ofNat_le.mpr hleNat)
    by_cases hz : 0 ≤ -z A
    · have htoNat : (Int.toNat (-z A) : ℤ) = -z A := Int.toNat_of_nonneg hz
      simpa [htoNat] using hleInt
    · have hz' : -z A ≤ 0 := le_of_lt (lt_of_not_ge hz)
      exact hz'.trans (Int.natCast_nonneg m)
  have hnonneg : ∀ A ∈ s, 0 ≤ z A + (ℓ : ℤ) := by
    intro A hA
    have hle : -z A ≤ (m : ℤ) := hle_m A hA
    have hnonneg_m : 0 ≤ z A + (m : ℤ) := by
      have := add_le_add_left hle (z A)
      simpa [add_comm, add_left_comm, add_assoc] using this
    have hle_mℓ : (m : ℤ) ≤ ℓ := by
      have : (m : ℤ) ≤ m + 1 := by linarith
      simpa [ℓ] using this
    have hle' : z A + (m : ℤ) ≤ z A + (ℓ : ℤ) := by
      have := add_le_add_left hle_mℓ (z A)
      simpa [add_comm, add_left_comm, add_assoc] using this
    exact le_trans hnonneg_m hle'
  have hpos : ∃ A ∈ s, 0 < v A := by
    rcases hne with ⟨A, hA⟩
    have hnonnegA : 0 ≤ z A + (ℓ : ℤ) := hnonneg A hA
    have hposInt : (1 : ℤ) ≤ z A + (ℓ : ℤ) := by
      have hle : -z A ≤ (m : ℤ) := hle_m A hA
      have hnonneg_m : 0 ≤ z A + (m : ℤ) := by
        have := add_le_add_left hle (z A)
        simpa [add_comm, add_left_comm, add_assoc] using this
      have : (1 : ℤ) ≤ z A + (m : ℤ) + 1 := by linarith
      simpa [ℓ, add_assoc, add_left_comm, add_comm] using this
    have hleNat : 1 ≤ Int.toNat (z A + (ℓ : ℤ)) :=
      (Int.le_toNat (n := 1) (z := z A + (ℓ : ℤ)) hnonnegA).2 hposInt
    have hposNat : 0 < Int.toNat (z A + (ℓ : ℤ)) :=
      lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) hleNat
    refine ⟨A, hA, ?_⟩
    have hA' : A ∈ s := by simpa [s] using hA
    have hvA : v A = Int.toNat (z A + (ℓ : ℤ)) := by simp [v, hA', s]
    have hposNat' : (0 : ℕ) < Int.toNat (z A + (ℓ : ℤ)) := hposNat
    simpa [hvA] using hposNat'
  have hEq :
      z = fun A => (v A : ℤ) - (ℓ : ℤ) * ballotVectorOneZ cand A := by
    funext A
    by_cases hA : A ∈ s
    · have hnonnegA : 0 ≤ z A + (ℓ : ℤ) := hnonneg A hA
      have htoNat : (Int.toNat (z A + (ℓ : ℤ)) : ℤ) = z A + (ℓ : ℤ) :=
        Int.toNat_of_nonneg hnonnegA
      have hAone : ballotVectorOneZ cand A = 1 := by
        simp [ballotVectorOneZ, ballotVectorOne, s, hA]
      simp [v, hA, hAone, htoNat, sub_eq_add_neg, add_assoc]
    · have hAone : ballotVectorOneZ cand A = 0 := by
        simp [ballotVectorOneZ, ballotVectorOne, s, hA]
      simp [v, hA, hAone, hzero A hA]
  exact ⟨⟨v, ℓ, hzero', hpos, hEq⟩⟩

structure RatRepExt (cand : Finset C) (q : Vector C) where
  z : VectorZ C
  ℓ : ℕ
  hℓ : 0 < ℓ
  hrep : IntRepExt cand z
  eqn : q = fun A => (z A : ℚ) / ℓ

def RatRepExt.permute (cand : Finset C) (τ : Equiv.Perm C) {q : Vector C}
    (rep : RatRepExt cand q) : RatRepExt (cand.image τ) (permuteVector τ q) := by
  classical
  rcases rep with ⟨z, ℓ, hℓ, hrep, hq⟩
  refine ⟨permuteVectorZ τ z, ℓ, hℓ, IntRepExt.permute cand τ hrep, ?_⟩
  funext A
  have hqA := congrArg (fun f => f (A.image τ.symm)) hq
  simpa [permuteVector, permuteVectorZ] using hqA

lemma RatRepExt.exists_of_support (cand : Finset C) (q : Vector C)
    (hzero : IsBallotVector cand q) (hne : (ballotSpaceC cand).Nonempty) :
    Nonempty (RatRepExt cand q) := by
  classical
  let s := ballotSpaceC cand
  let ℓ : ℕ := Finset.prod s (fun A => (q A).den)
  have hℓpos : 0 < ℓ := by
    unfold ℓ
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro A s hA hs
      have hden : 0 < (q A).den := (q A).den_pos
      have hmul : 0 < (q A).den * ∏ x ∈ s, (q x).den := Nat.mul_pos hden hs
      simpa [Finset.prod_insert, hA] using hmul
  let z : VectorZ C := fun A =>
    if hA : A ∈ s then
      (q A).num * (ℓ / (q A).den : ℤ)
    else 0
  have hz_zero : IsBallotVector cand z := by
    intro A hA
    have hA' : A ∉ s := by simpa [s] using hA
    simp [z, hA', s]
  have hdiv : ∀ A ∈ s, (q A).den ∣ ℓ := by
    intro A hA
    exact Finset.dvd_prod_of_mem (fun A => (q A).den) hA
  have hq : q = fun A => (z A : ℚ) / ℓ := by
    funext A
    by_cases hA : A ∈ s
    · have hqA : q A = (q A).num / (q A).den := by
        simpa using (Rat.num_div_den (q A)).symm
      have hmul : (ℓ / (q A).den) * (q A).den = ℓ :=
        Nat.div_mul_cancel (hdiv A hA)
      have hℓ' : (ℓ : ℚ) ≠ 0 := by
        exact_mod_cast (ne_of_gt hℓpos)
      have hden' : (q A).den ≠ 0 := (q A).den_ne_zero
      have hzA : z A = (q A).num * (ℓ / (q A).den : ℤ) := by
        simp [z, hA, s]
      have hgoalZ : z A * (q A).den = (ℓ : ℤ) * (q A).num := by
        calc
          z A * (q A).den
              = (q A).num * (ℓ / (q A).den : ℤ) * (q A).den := by
                simp [hzA]
          _ = (q A).num * (((ℓ / (q A).den : ℕ) : ℤ) * (q A).den) := by ac_rfl
          _ = (q A).num * (ℓ : ℤ) := by
            have hmulZ' : (ℓ / (q A).den : ℤ) * (q A).den = (ℓ : ℤ) := by
              exact_mod_cast hmul
            simpa [hmulZ']
          _ = (ℓ : ℤ) * (q A).num := by ac_rfl
      have hgoalQ : (z A : ℚ) * (q A).den = (ℓ : ℚ) * (q A).num := by
        exact_mod_cast hgoalZ
      have hcalc : (z A : ℚ) / ℓ = (q A).num / (q A).den := by
        field_simp [hℓ', hden']
        simpa using hgoalQ
      exact hqA.trans hcalc.symm
    · have hA' : A ∉ ballotSpaceC cand := by simpa [s] using hA
      have hqA : q A = 0 := hzero A hA'
      have hzA : z A = 0 := by simp [z, hA, s]
      have hℓ' : (ℓ : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hℓpos)
      simp [hqA, hzA]
  obtain ⟨hrep⟩ :=
    IntRepExt.exists_of_support (cand := cand) (z := z) (hzero := hz_zero) (hne := hne)
  exact ⟨⟨z, ℓ, hℓpos, hrep, hq⟩⟩

lemma RatRepExt.isBallotVector (cand : Finset C) {q : Vector C}
    (rep : RatRepExt cand q) : IsBallotVector cand q := by
  rcases rep with ⟨z, ℓ, hℓ, hrep, hq⟩
  rcases hrep with ⟨v, m, hzero, hpos, hz⟩
  intro A hA
  have hzA := congrArg (fun f => f A) hz
  have hqA := congrArg (fun f => f A) hq
  have hOne : ballotVectorOneZ cand A = 0 := by
    simp [ballotVectorOneZ, ballotVectorOne, hA]
  have hz0 : z A = 0 := by
    have hv0 : v A = 0 := hzero A hA
    simpa [hOne, hv0] using hzA
  have : q A = (z A : ℚ) / ℓ := hqA
  simp [this, hz0]

def IntRepExt.scale (cand : Finset C) {z : VectorZ C} (rep : IntRepExt cand z)
    (n : ℕ) (hn : 0 < n) : IntRepExt cand (scaleVectorZ (C := C) n z) := by
  classical
  rcases rep with ⟨v, ℓ, hzero, hpos, hz⟩
  refine ⟨scaleBallots v n, n * ℓ, scaleBallots_zero cand v n hzero,
    scaleBallots_pos cand v n hn hpos, ?_⟩
  funext A
  have hzA := congrArg (fun f => f A) hz
  simp [scaleVectorZ, scaleBallots, hzA, mul_sub, mul_assoc, ballotVectorOneZ]

def IntRepExt.add (cand : Finset C) {z1 z2 : VectorZ C}
    (rep1 : IntRepExt cand z1) (rep2 : IntRepExt cand z2) :
    IntRepExt cand (z1 + z2) := by
  classical
  rcases rep1 with ⟨v1, ℓ1, hzero1, hpos1, hz1⟩
  rcases rep2 with ⟨v2, ℓ2, hzero2, hpos2, hz2⟩
  refine ⟨addBallots v1 v2, ℓ1 + ℓ2,
    addBallots_zero cand v1 v2 hzero1 hzero2,
    addBallots_pos cand v1 v2 hpos1, ?_⟩
  funext A
  have hz1A := congrArg (fun f => f A) hz1
  have hz2A := congrArg (fun f => f A) hz2
  simp [addBallots, hz1A, hz2A, add_mul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

def RatRepExt.scale (cand : Finset C) {q : Vector C} (rep : RatRepExt cand q)
    (n : ℕ) (hn : 0 < n) : RatRepExt cand (scaleVectorQ n q) := by
  classical
  rcases rep with ⟨z, ℓ, hℓ, hrep, hq⟩
  refine ⟨scaleVectorZ (C := C) n z, ℓ, hℓ, IntRepExt.scale (cand := cand) hrep n hn, ?_⟩
  funext A
  have hqA := congrArg (fun f => f A) hq
  calc
    scaleVectorQ n q A = (n : ℚ) * q A := rfl
    _ = (n : ℚ) * ((z A : ℚ) / ℓ) := by simpa [hqA]
    _ = ((n : ℚ) * (z A : ℚ)) / ℓ := by
      simpa using (mul_div (n : ℚ) (z A : ℚ) (ℓ : ℚ))
    _ = (scaleVectorZ (C := C) n z A : ℚ) / ℓ := by
      simp [scaleVectorZ, Int.cast_mul, mul_comm]

def RatRepExt.add (cand : Finset C) {q1 q2 : Vector C}
    (rep1 : RatRepExt cand q1) (rep2 : RatRepExt cand q2) :
    RatRepExt cand (q1 + q2) := by
  classical
  rcases rep1 with ⟨z1, ℓ1, hℓ1, hrep1, hq1⟩
  rcases rep2 with ⟨z2, ℓ2, hℓ2, hrep2, hq2⟩
  let zSum : VectorZ C := scaleVectorZ (C := C) ℓ2 z1 + scaleVectorZ (C := C) ℓ1 z2
  have hrepSum : IntRepExt cand zSum :=
    IntRepExt.add cand
      (IntRepExt.scale (cand := cand) hrep1 ℓ2 hℓ2)
      (IntRepExt.scale (cand := cand) hrep2 ℓ1 hℓ1)
  refine ⟨zSum, ℓ1 * ℓ2, Nat.mul_pos hℓ1 hℓ2, hrepSum, ?_⟩
  funext A
  have hq1A := congrArg (fun f => f A) hq1
  have hq2A := congrArg (fun f => f A) hq2
  have hℓ1' : (ℓ1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hℓ1)
  have hℓ2' : (ℓ2 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hℓ2)
  calc
    (q1 + q2) A = q1 A + q2 A := rfl
    _ = (z1 A : ℚ) / ℓ1 + (z2 A : ℚ) / ℓ2 := by
      simpa [hq1A, hq2A]
    _ = ((ℓ2 : ℚ) * (z1 A : ℚ) + (ℓ1 : ℚ) * (z2 A : ℚ)) / (ℓ1 * ℓ2) := by
      field_simp [hℓ1', hℓ2']
    _ = (zSum A : ℚ) / ((ℓ1 : ℚ) * (ℓ2 : ℚ)) := by
      simp [zSum, scaleVectorZ, Int.cast_add, Int.cast_mul, add_comm, mul_comm]
    _ = (zSum A : ℚ) / ((ℓ1 * ℓ2 : ℕ) : ℚ) := by
      simpa [Nat.cast_mul]

noncomputable def gIntExt (f : Rule.{u} C) (cand : Finset C) (z : VectorZ C)
    (rep : IntRepExt cand z) : Finset (Finset C) :=
  gNatExt f cand rep.v rep.hzero rep.hpos

lemma gIntExt_nonempty (f : Rule.{u} C) (cand : Finset C) (z : VectorZ C)
    (rep : IntRepExt cand z) (k : ℕ) (hwf : Rule.WellFormed f k) :
    (gIntExt f cand z rep).Nonempty := by
  exact gNatExt_nonempty (f := f) (cand := cand) (v := rep.v) (hzero := rep.hzero)
    (hpos := rep.hpos) (k := k) hwf

noncomputable def gRatExt (f : Rule.{u} C) (cand : Finset C) (q : Vector C)
    (rep : RatRepExt cand q) : Finset (Finset C) :=
  gIntExt f cand rep.z rep.hrep

lemma gRatExt_nonempty (f : Rule.{u} C) (cand : Finset C) (q : Vector C)
    (rep : RatRepExt cand q) (k : ℕ) (hwf : Rule.WellFormed f k) :
    (gRatExt f cand q rep).Nonempty := by
  exact gIntExt_nonempty (f := f) (cand := cand) (z := rep.z) (rep := rep.hrep)
    (k := k) hwf

lemma gIntExt_natScale (f : Rule.{u} C) (cand : Finset C) (k : ℕ)
    (z : VectorZ C) (rep : IntRepExt cand z) (n : ℕ) (hn : 0 < n)
    (hcons : Rule.Consistent f) (hbc : Rule.BallotCountInvariant f cand)
    (hwf : Rule.WellFormed f k) :
    gIntExt f cand (scaleVectorZ (C := C) n z) (IntRepExt.scale (cand := cand) rep n hn) =
      gIntExt f cand z rep := by
  rcases rep with ⟨v, ℓ, hzero, hpos, hz⟩
  have hscale :=
    gNatExt_natScale (f := f) (cand := cand) (k := k)
      (v := v) (hzero := hzero) (hpos := hpos) (n := n) (hn := hn)
      (hcons := hcons) (hbc := hbc) (hwf := hwf)
  simpa [gIntExt, IntRepExt.scale, scaleVectorZ, hz, hzero, hpos,
    scaleBallots_zero, scaleBallots_pos] using hscale

lemma gIntExt_consistent (f : Rule.{u} C) (cand : Finset C)
    (hcons : Rule.Consistent f) (hbc : Rule.BallotCountInvariant f cand)
    {z1 z2 : VectorZ C} (rep1 : IntRepExt cand z1) (rep2 : IntRepExt cand z2)
    (hinter : (gIntExt f cand z1 rep1 ∩ gIntExt f cand z2 rep2).Nonempty) :
    gIntExt f cand (z1 + z2) (IntRepExt.add cand rep1 rep2) =
      gIntExt f cand z1 rep1 ∩ gIntExt f cand z2 rep2 := by
  rcases rep1 with ⟨v1, ℓ1, hzero1, hpos1, hz1⟩
  rcases rep2 with ⟨v2, ℓ2, hzero2, hpos2, hz2⟩
  have hinter' :
      (gNatExt f cand v1 hzero1 hpos1 ∩ gNatExt f cand v2 hzero2 hpos2).Nonempty := by
    simpa [gIntExt] using hinter
  have hcons' :=
    gNatExt_consistent (f := f) (cand := cand)
      (v1 := v1) (v2 := v2) (hzero1 := hzero1) (hpos1 := hpos1)
      (hzero2 := hzero2) (hpos2 := hpos2) (hcons := hcons) (hbc := hbc) hinter'
  simpa [gIntExt, IntRepExt.add, addBallots, hz1, hz2] using hcons'

lemma gIntExt_eq_of_rep (f : Rule.{u} C) (cand : Finset C) (z : VectorZ C)
    (rep1 rep2 : IntRepExt cand z)
    (hshift :
      ∀ (v : Finset C → ℕ) (ℓ : ℕ)
        (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
        (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A),
        gNatExt f cand (addBallotOnes cand v ℓ)
            (addBallotOnes_zero cand v hzero ℓ)
            (addBallotOnes_pos cand v hpos ℓ) =
          gNatExt f cand v hzero hpos) :
    gIntExt f cand z rep1 = gIntExt f cand z rep2 := by
  classical
  rcases rep1 with ⟨v1, ℓ1, hzero1, hpos1, hz1⟩
  rcases rep2 with ⟨v2, ℓ2, hzero2, hpos2, hz2⟩
  have hshift1 :
      gNatExt f cand (addBallotOnes cand v1 ℓ2)
          (addBallotOnes_zero cand v1 hzero1 ℓ2)
          (addBallotOnes_pos cand v1 hpos1 ℓ2) =
        gNatExt f cand v1 hzero1 hpos1 := by
    exact hshift v1 ℓ2 hzero1 hpos1
  have hshift2 :
      gNatExt f cand (addBallotOnes cand v2 ℓ1)
          (addBallotOnes_zero cand v2 hzero2 ℓ1)
          (addBallotOnes_pos cand v2 hpos2 ℓ1) =
        gNatExt f cand v2 hzero2 hpos2 := by
    exact hshift v2 ℓ1 hzero2 hpos2
  have hEq :
      addBallotOnes cand v1 ℓ2 = addBallotOnes cand v2 ℓ1 := by
    funext A
    have hz1' := congrArg (fun f => f A) hz1
    have hz2' := congrArg (fun f => f A) hz2
    simp only [ballotVectorOneZ] at hz1'
    simp only [ballotVectorOneZ] at hz2'
    have hEqZ :
        (v1 A + ℓ2 * ballotVectorOne cand A : ℤ) =
          (v2 A + ℓ1 * ballotVectorOne cand A : ℤ) := by
      linarith
    exact Int.ofNat.inj hEqZ
  have hEq' :
      gNatExt f cand (addBallotOnes cand v1 ℓ2)
          (addBallotOnes_zero cand v1 hzero1 ℓ2)
          (addBallotOnes_pos cand v1 hpos1 ℓ2) =
        gNatExt f cand (addBallotOnes cand v2 ℓ1)
          (addBallotOnes_zero cand v2 hzero2 ℓ1)
          (addBallotOnes_pos cand v2 hpos2 ℓ1) := by
    simpa [hEq]
  simpa [gIntExt, hshift1, hshift2] using hEq'

lemma gIntExt_eq_of_rep_full (f : Rule.{u} C) (cand : Finset C) (k : ℕ) (z : VectorZ C)
    (rep1 rep2 : IntRepExt cand z) (hne : (ballotSpaceC cand).Nonempty)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gIntExt f cand z rep1 = gIntExt f cand z rep2 := by
  refine gIntExt_eq_of_rep (f := f) (cand := cand) (z := z) rep1 rep2 ?_
  intro v ℓ hzero hpos
  exact gNatExt_addBallotOnes (f := f) (cand := cand) (k := k) (hne := hne)
    (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
    (v := v) (hzero := hzero) (hpos := hpos) (ℓ := ℓ)

lemma gIntExt_neutral (f : Rule.{u} C) (cand : Finset C) (z : VectorZ C)
    (rep : IntRepExt cand z) (τ : Equiv.Perm C)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) :
    gIntExt f (cand.image τ) (permuteVectorZ τ z) (IntRepExt.permute cand τ rep) =
      permuteCommittees τ (gIntExt f cand z rep) := by
  rcases rep with ⟨v, ℓ, hzero, hpos, hz⟩
  simpa [gIntExt, IntRepExt.permute, hz] using
    (gNatExt_neutral (f := f) (cand := cand) (v := v)
      (hzero := hzero) (hpos := hpos) (τ := τ) (hneu := hneu) (hbc := hbc))

lemma gRatExt_natScale (f : Rule.{u} C) (cand : Finset C) (k : ℕ)
    (q : Vector C) (rep : RatRepExt cand q) (n : ℕ) (hn : 0 < n)
    (hcons : Rule.Consistent f) (hbc : Rule.BallotCountInvariant f cand)
    (hwf : Rule.WellFormed f k) :
    gRatExt f cand (scaleVectorQ n q) (RatRepExt.scale (cand := cand) rep n hn) =
      gRatExt f cand q rep := by
  rcases rep with ⟨z, ℓ, hℓ, hrep, hq⟩
  simpa [gRatExt, RatRepExt.scale, scaleVectorQ] using
    (gIntExt_natScale (f := f) (cand := cand) (k := k)
      (z := z) (rep := hrep) (n := n) (hn := hn)
      (hcons := hcons) (hbc := hbc) (hwf := hwf))

lemma gRatExt_consistent_add (f : Rule.{u} C) (cand : Finset C) (k : ℕ)
    (q1 q2 : Vector C) (rep1 : RatRepExt cand q1) (rep2 : RatRepExt cand q2)
    (hcons : Rule.Consistent f) (hbc : Rule.BallotCountInvariant f cand)
    (hwf : Rule.WellFormed f k)
    (hinter : (gRatExt f cand q1 rep1 ∩ gRatExt f cand q2 rep2).Nonempty) :
    gRatExt f cand (q1 + q2) (RatRepExt.add cand rep1 rep2) =
      gRatExt f cand q1 rep1 ∩ gRatExt f cand q2 rep2 := by
  rcases rep1 with ⟨z1, ℓ1, hℓ1, hrep1, hq1⟩
  rcases rep2 with ⟨z2, ℓ2, hℓ2, hrep2, hq2⟩
  have hscale1 :
      gIntExt f cand (scaleVectorZ (C := C) ℓ2 z1)
          (IntRepExt.scale (cand := cand) hrep1 ℓ2 hℓ2) =
        gIntExt f cand z1 hrep1 :=
    gIntExt_natScale (f := f) (cand := cand) (k := k) (z := z1) (rep := hrep1)
      (n := ℓ2) (hn := hℓ2) (hcons := hcons) (hbc := hbc) (hwf := hwf)
  have hscale2 :
      gIntExt f cand (scaleVectorZ (C := C) ℓ1 z2)
          (IntRepExt.scale (cand := cand) hrep2 ℓ1 hℓ1) =
        gIntExt f cand z2 hrep2 :=
    gIntExt_natScale (f := f) (cand := cand) (k := k) (z := z2) (rep := hrep2)
      (n := ℓ1) (hn := hℓ1) (hcons := hcons) (hbc := hbc) (hwf := hwf)
  have hinter' :
      (gIntExt f cand (scaleVectorZ (C := C) ℓ2 z1)
          (IntRepExt.scale (cand := cand) hrep1 ℓ2 hℓ2) ∩
        gIntExt f cand (scaleVectorZ (C := C) ℓ1 z2)
          (IntRepExt.scale (cand := cand) hrep2 ℓ1 hℓ1)).Nonempty := by
    simpa [gRatExt, hscale1, hscale2] using hinter
  have hcons' :=
    gIntExt_consistent (f := f) (cand := cand) (hcons := hcons) (hbc := hbc)
      (rep1 := IntRepExt.scale (cand := cand) hrep1 ℓ2 hℓ2)
      (rep2 := IntRepExt.scale (cand := cand) hrep2 ℓ1 hℓ1) hinter'
  have hcons'' :
      gIntExt f cand (scaleVectorZ (C := C) ℓ2 z1 + scaleVectorZ (C := C) ℓ1 z2)
          (IntRepExt.add cand
            (IntRepExt.scale (cand := cand) hrep1 ℓ2 hℓ2)
            (IntRepExt.scale (cand := cand) hrep2 ℓ1 hℓ1)) =
        gIntExt f cand z1 hrep1 ∩ gIntExt f cand z2 hrep2 := by
    simpa [hscale1, hscale2] using hcons'
  simpa [gRatExt, RatRepExt.add] using hcons''

lemma gRatExt_eq_of_rep_full (f : Rule.{u} C) (cand : Finset C) (k : ℕ) (q : Vector C)
    (rep1 rep2 : RatRepExt cand q) (hne : (ballotSpaceC cand).Nonempty)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gRatExt f cand q rep1 = gRatExt f cand q rep2 := by
  classical
  rcases rep1 with ⟨z1, ℓ1, hℓ1, hrep1, hq1⟩
  rcases rep2 with ⟨z2, ℓ2, hℓ2, hrep2, hq2⟩
  have hℓ1' : (ℓ1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hℓ1)
  have hℓ2' : (ℓ2 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hℓ2)
  have hscale1 :
      gIntExt f cand (scaleVectorZ (C := C) ℓ2 z1)
          (IntRepExt.scale (cand := cand) hrep1 ℓ2 hℓ2) =
        gIntExt f cand z1 hrep1 :=
    gIntExt_natScale (f := f) (cand := cand) (k := k) (z := z1) (rep := hrep1)
      (n := ℓ2) (hn := hℓ2) (hcons := hcons) (hbc := hbc) (hwf := hwf)
  have hscale2 :
      gIntExt f cand (scaleVectorZ (C := C) ℓ1 z2)
          (IntRepExt.scale (cand := cand) hrep2 ℓ1 hℓ1) =
        gIntExt f cand z2 hrep2 :=
    gIntExt_natScale (f := f) (cand := cand) (k := k) (z := z2) (rep := hrep2)
      (n := ℓ1) (hn := hℓ1) (hcons := hcons) (hbc := hbc) (hwf := hwf)
  have hEq : scaleVectorZ (C := C) ℓ2 z1 = scaleVectorZ (C := C) ℓ1 z2 := by
    funext A
    have hq1A := congrArg (fun f => f A) hq1
    have hq2A := congrArg (fun f => f A) hq2
    have hqA : (z1 A : ℚ) / ℓ1 = (z2 A : ℚ) / ℓ2 := by
      exact hq1A.symm.trans hq2A
    have hqA' := hqA
    field_simp [hℓ1', hℓ2'] at hqA'
    apply (Int.cast_inj (α := ℚ)).1
    simpa [scaleVectorZ, Int.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hqA'
  let rep2' : IntRepExt cand (scaleVectorZ (C := C) ℓ2 z1) :=
    hEq ▸ (IntRepExt.scale (cand := cand) hrep2 ℓ1 hℓ1)
  have hEq'' :
      gIntExt f cand (scaleVectorZ (C := C) ℓ2 z1)
          (IntRepExt.scale (cand := cand) hrep1 ℓ2 hℓ2) =
        gIntExt f cand (scaleVectorZ (C := C) ℓ2 z1) rep2' := by
    exact gIntExt_eq_of_rep_full (f := f) (cand := cand) (k := k)
      (z := scaleVectorZ (C := C) ℓ2 z1)
      (rep1 := IntRepExt.scale (cand := cand) hrep1 ℓ2 hℓ2)
      (rep2 := rep2') (hne := hne) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hEq' :
      gIntExt f cand (scaleVectorZ (C := C) ℓ2 z1)
          (IntRepExt.scale (cand := cand) hrep1 ℓ2 hℓ2) =
        gIntExt f cand (scaleVectorZ (C := C) ℓ1 z2)
          (IntRepExt.scale (cand := cand) hrep2 ℓ1 hℓ1) := by
    rw [hEq'']
    congr 1
    · dsimp [rep2']
      have lem {α : Sort _} {a b : α} (h : a = b) {P : α → Sort _} (x : P b) :
          HEq (h ▸ x) x := by
        cases h
        rfl
      exact lem hEq _
  simpa [gRatExt, hscale1, hscale2] using hEq'

lemma gRatExt_neutral (f : Rule.{u} C) (cand : Finset C) (q : Vector C)
    (rep : RatRepExt cand q) (τ : Equiv.Perm C)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) :
    gRatExt f (cand.image τ) (permuteVector τ q) (RatRepExt.permute cand τ rep) =
      permuteCommittees τ (gRatExt f cand q rep) := by
  rcases rep with ⟨z, ℓ, hℓ, hrep, hq⟩
  simpa [gRatExt, RatRepExt.permute] using
    (gIntExt_neutral (f := f) (cand := cand) (z := z) (rep := hrep)
      (τ := τ) (hneu := hneu) (hbc := hbc))

end DongLederer
