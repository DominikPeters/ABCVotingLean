import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

import ABCVoting.Characterizations.DongLederer.Convexity

namespace DongLederer

open Finset Profile
open scoped BigOperators

variable {C : Type*} [DecidableEq C]

def ballotSpaceC (cand : Finset C) : Finset (Finset C) :=
  cand.powerset.erase ∅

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

def ballotProfile (cand A : Finset C) (hA : A ∈ ballotSpaceC cand) (n : ℕ) (hn : 0 < n) :
    Profile ℕ C where
  voters := Finset.range n
  candidates := cand
  approves := fun _ => A
  approves_subset := by
    intro v hv
    exact (mem_ballotSpaceC_iff.mp hA).1
  approves_nonempty := by
    intro v hv
    exact (mem_ballotSpaceC_iff.mp hA).2
  voters_nonempty := by
    exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)

lemma countBallot_ballotProfile (cand A B : Finset C) (hA : A ∈ ballotSpaceC cand)
    (n : ℕ) (hn : 0 < n) :
    countBallot (ballotProfile cand A hA n hn) B =
      (if B = A then n else 0) := by
  classical
  unfold countBallot ballotProfile
  by_cases hBA : B = A
  · subst hBA
    simp
  · have hfilter : (Finset.range n).filter (fun _ => A = B) = ∅ := by
      apply (Finset.filter_eq_empty_iff).2
      intro x hx hEq
      exact hBA hEq.symm
    simp [hBA, hfilter]

lemma profileVectorRat_ballotProfile (cand A : Finset C) (hA : A ∈ ballotSpaceC cand)
    (n : ℕ) (hn : 0 < n) :
    profileVectorRat (ballotProfile cand A hA n hn) =
      fun B => (if B = A then (n : ℚ) else 0) := by
  funext B
  simp [profileVectorRat, countBallot_ballotProfile]

def Rule.BallotCountInvariant (f : Rule ℕ C) (cand : Finset C) : Prop :=
  ∀ P Q : Profile ℕ C, P.candidates = cand → Q.candidates = cand →
    profileVectorRat P = profileVectorRat Q → f P = f Q

lemma Rule.BallotCountInvariant.image (f : Rule ℕ C) (cand : Finset C) (τ : Equiv.Perm C)
    (hbc : Rule.BallotCountInvariant f cand) (hneu : Rule.Neutral f) :
    Rule.BallotCountInvariant f (cand.image τ) := by
  intro P Q hPcand hQcand hvec
  have hPcand' : (Profile.permuteCandidates τ.symm P).candidates = cand := by
    simp [Profile.permuteCandidates, hPcand, Finset.image_image]
  have hQcand' : (Profile.permuteCandidates τ.symm Q).candidates = cand := by
    simp [Profile.permuteCandidates, hQcand, Finset.image_image]
  have hvec' :
      profileVectorRat (Profile.permuteCandidates τ.symm P) =
        profileVectorRat (Profile.permuteCandidates τ.symm Q) := by
    funext A
    have hP := congrArg (fun f => f A) (profileVectorRat_permuteCandidates (τ := τ.symm) (P := P))
    have hQ := congrArg (fun f => f A) (profileVectorRat_permuteCandidates (τ := τ.symm) (P := Q))
    have hvecA := congrArg (fun f => f (A.image τ)) hvec
    exact hP.trans (hvecA.trans hQ.symm)
  have hbc' := hbc _ _ hPcand' hQcand' hvec'
  have hP :
      permuteCommittees τ (f (Profile.permuteCandidates τ.symm P)) = f P := by
    have h := congrArg (permuteCommittees τ) (hneu P τ.symm)
    classical
    have hperm : permuteCommittees τ (permuteCommittees τ.symm (f P)) = f P := by
      ext W
      constructor
      · intro hW
        rcases Finset.mem_image.mp hW with ⟨W', hW', rfl⟩
        rcases Finset.mem_image.mp hW' with ⟨W0, hW0, rfl⟩
        simpa [permuteCommittee, Finset.image_image] using hW0
      · intro hW
        refine Finset.mem_image.mpr ?_
        refine ⟨permuteCommittee τ.symm W, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨W, hW, rfl⟩
        · simpa [permuteCommittee, Finset.image_image] using
            (permuteCommittee_symm (τ := τ) (W := W))
    exact h.trans hperm
  have hQ :
      permuteCommittees τ (f (Profile.permuteCandidates τ.symm Q)) = f Q := by
    have h := congrArg (permuteCommittees τ) (hneu Q τ.symm)
    classical
    have hperm : permuteCommittees τ (permuteCommittees τ.symm (f Q)) = f Q := by
      ext W
      constructor
      · intro hW
        rcases Finset.mem_image.mp hW with ⟨W', hW', rfl⟩
        rcases Finset.mem_image.mp hW' with ⟨W0, hW0, rfl⟩
        simpa [permuteCommittee, Finset.image_image] using hW0
      · intro hW
        refine Finset.mem_image.mpr ?_
        refine ⟨permuteCommittee τ.symm W, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨W, hW, rfl⟩
        · simpa [permuteCommittee, Finset.image_image] using
            (permuteCommittee_symm (τ := τ) (W := W))
    exact h.trans hperm
  have hPQ := congrArg (permuteCommittees τ) hbc'
  simpa [hP, hQ] using hPQ

def ballotsPos (cand : Finset C) (v : Finset C → ℕ) : Finset (Finset C) :=
  (ballotSpaceC cand).filter (fun A => 0 < v A)

lemma exists_profile_of_vector_support (cand : Finset C) :
    ∀ (S : Finset (Finset C)) (v : Finset C → ℕ),
      S ⊆ ballotSpaceC cand →
      (∀ A ∈ S, 0 < v A) →
      (∀ A, A ∉ S → v A = 0) →
      S.Nonempty →
      ∃ P : Profile ℕ C, P.candidates = cand ∧
        profileVectorRat P = fun A => (v A : ℚ) := by
  classical
  intro S
  refine Finset.induction_on S ?base ?step
  · intro v hSsub hpos hzero hne
    rcases hne with ⟨A, hA⟩
    cases hA
  · intro A S hA hIH v hSsub hpos hzero hne
    have hAin : A ∈ ballotSpaceC cand := by
      exact hSsub (by simp [hA])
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
      obtain ⟨P', hPcand, hPvec⟩ := hIH v' hSsub' hpos' hzero' hSnonempty
      refine ⟨
        sumDisjointify (ballotProfile cand A hAin (v A) hApos) P'
          (hcand := by simp [ballotProfile, hPcand]),
        ?_⟩
      constructor
      · simp [sumDisjointify, ballotProfile]
      · have hsum :=
          profileVectorRat_sumDisjointify
            (P := ballotProfile cand A hAin (v A) hApos) (Q := P')
            (hcand := by simp [ballotProfile, hPcand])
        have hPvec' : profileVectorRat P' = fun B => (v' B : ℚ) := by
          funext B
          simpa using congrArg (fun f => f B) hPvec
        funext B
        by_cases hBA : B = A
        · subst hBA
          simp [hsum, profileVectorRat_ballotProfile, hPvec', v']
        · simp [hsum, profileVectorRat_ballotProfile, hPvec', v', hBA]
    · have hSempty : S = ∅ := by
        exact Finset.not_nonempty_iff_eq_empty.mp hSnonempty
      have hSsingle : insert A S = {A} := by
        simp [hSempty]
      refine ⟨ballotProfile cand A hAin (v A) hApos, ?_⟩
      refine ⟨rfl, ?_⟩
      funext B
      by_cases hBA : B = A
      · subst hBA
        simp [profileVectorRat_ballotProfile]
      · have hBnot : B ∉ insert A S := by
          intro hB
          rcases Finset.mem_insert.mp hB with hBA' | hB'
          · exact hBA hBA'
          · simpa [hSempty] using hB'
        have hzeroB : v B = 0 := hzero B hBnot
        simp [profileVectorRat_ballotProfile, hBA, hzeroB]

lemma exists_profile_of_vector (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) :
    ∃ P : Profile ℕ C, P.candidates = cand ∧
      profileVectorRat P = fun A => (v A : ℚ) := by
  classical
  set S := ballotsPos cand v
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
  exact exists_profile_of_vector_support cand S v hSsub hpos' hzero' hne

noncomputable def profileOfNatVector (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) : Profile ℕ C :=
  Classical.choose (exists_profile_of_vector cand v hzero hpos)

lemma profileOfNatVector_candidates (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) :
    (profileOfNatVector cand v hzero hpos).candidates = cand :=
  (Classical.choose_spec (exists_profile_of_vector cand v hzero hpos)).1

lemma profileOfNatVector_vector (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) :
    profileVectorRat (profileOfNatVector cand v hzero hpos) = fun A => (v A : ℚ) :=
  (Classical.choose_spec (exists_profile_of_vector cand v hzero hpos)).2

noncomputable def gNat (f : Rule ℕ C) (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) : Finset (Finset C) :=
  f (profileOfNatVector cand v hzero hpos)

lemma gNat_nonempty (f : Rule ℕ C) (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) (k : ℕ) (hwf : Rule.WellFormed f k) :
    (gNat f cand v hzero hpos).Nonempty := by
  simpa [gNat] using (hwf (profileOfNatVector cand v hzero hpos)).1

lemma gNat_committee (f : Rule ℕ C) (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) (k : ℕ) (hwf : Rule.WellFormed f k)
    {W : Finset C} (hW : W ∈ gNat f cand v hzero hpos) :
    W ⊆ cand ∧ W.card = k := by
  have hWcomm := (hwf (profileOfNatVector cand v hzero hpos)).2 W hW
  refine ⟨?_, hWcomm.2⟩
  simpa [profileOfNatVector_candidates] using hWcomm.1

-- ============================================================================
-- EXTENDING THE DOMAIN TO ℤ AND ℚ (REPRESENTATION-BASED)
-- ============================================================================

abbrev VectorZ (C : Type*) := Finset C → ℤ

/-- The all-ones ballot vector on the ballot space. -/
def ballotVectorOne (cand : Finset C) : Finset C → ℕ :=
  fun A => if A ∈ ballotSpaceC cand then 1 else 0

lemma ballotVectorOne_zero (cand : Finset C) {A : Finset C} (hA : A ∉ ballotSpaceC cand) :
    ballotVectorOne cand A = 0 := by
  simp [ballotVectorOne, hA]

lemma ballotVectorOne_pos (cand : Finset C) (hne : (ballotSpaceC cand).Nonempty) :
    ∃ A ∈ ballotSpaceC cand, 0 < ballotVectorOne cand A := by
  rcases hne with ⟨A, hA⟩
  refine ⟨A, hA, ?_⟩
  simp [ballotVectorOne, hA]

noncomputable def fullBallotProfile (cand : Finset C) (hne : (ballotSpaceC cand).Nonempty) :
    Profile ℕ C :=
  profileOfNatVector cand (ballotVectorOne cand)
    (by intro A hA; exact ballotVectorOne_zero cand hA)
    (ballotVectorOne_pos cand hne)

lemma fullBallotProfile_candidates (cand : Finset C) (hne : (ballotSpaceC cand).Nonempty) :
    (fullBallotProfile cand hne).candidates = cand := by
  simp [fullBallotProfile, profileOfNatVector_candidates]

lemma profileVectorRat_fullBallotProfile (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) :
    profileVectorRat (fullBallotProfile cand hne) =
      fun A => (ballotVectorOne cand A : ℚ) := by
  simpa [fullBallotProfile] using
    (profileOfNatVector_vector (cand := cand) (v := ballotVectorOne cand)
      (hzero := by intro A hA; exact ballotVectorOne_zero cand hA)
      (hpos := ballotVectorOne_pos cand hne))

def ballotVectorOneZ (cand : Finset C) : VectorZ C :=
  fun A => (ballotVectorOne cand A : ℤ)

def ballotVectorOneQ (cand : Finset C) : Vector C :=
  fun A => (ballotVectorOne cand A : ℚ)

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
  have hcardW :
      W2.card ≤ (W1.image τ).card := by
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

def permuteVectorNat (τ : Equiv.Perm C) (v : Finset C → ℕ) : Finset C → ℕ :=
  fun A => v (A.image τ.symm)

def permuteVectorZ (τ : Equiv.Perm C) (z : VectorZ C) : VectorZ C :=
  fun A => z (A.image τ.symm)

lemma permuteVector_ballotVectorOne (cand : Finset C) (τ : Equiv.Perm C)
    (hCand : cand.image τ = cand) :
    permuteVector τ (ballotVectorOneQ cand) = ballotVectorOneQ cand := by
  funext A
  have hiff := mem_ballotSpaceC_iff_image (cand := cand) (A := A) (τ := τ) hCand
  by_cases hA : A ∈ ballotSpaceC cand
  · have hA' : A.image τ.symm ∈ ballotSpaceC cand := (hiff.mp hA)
    simp [ballotVectorOneQ, ballotVectorOne, permuteVector, hA, hA']
  · have hA' : A.image τ.symm ∉ ballotSpaceC cand := by
      intro hA'
      exact hA (hiff.mpr hA')
    simp [ballotVectorOneQ, ballotVectorOne, permuteVector, hA, hA']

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

lemma ballotSpaceC_nonempty_image (cand : Finset C) (τ : Equiv.Perm C)
    (hne : (ballotSpaceC cand).Nonempty) :
    (ballotSpaceC (cand.image τ)).Nonempty := by
  rcases hne with ⟨A, hA⟩
  refine ⟨A.image τ, ?_⟩
  have hA' : (A.image τ).image τ.symm ∈ ballotSpaceC cand := by
    simpa [Finset.image_image, Function.comp] using hA
  exact (mem_ballotSpaceC_iff_image_perm (cand := cand) (A := A.image τ) (τ := τ)).2 hA'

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

lemma IsBallotVector.permute (cand : Finset C) (τ : Equiv.Perm C) (q : Vector C)
    (hzero : IsBallotVector cand q) :
    IsBallotVector (cand.image τ) (permuteVector τ q) := by
  intro A hA
  have hA' : A.image τ.symm ∉ ballotSpaceC cand := by
    intro hA'
    exact hA ((mem_ballotSpaceC_iff_image_perm (cand := cand) (A := A) (τ := τ)).2 hA')
  simpa [permuteVector] using hzero (A := A.image τ.symm) hA'

lemma fullBallotProfile_winners (f : Rule ℕ C) (cand : Finset C) (k : ℕ)
    (hne : (ballotSpaceC cand).Nonempty) (hbc : Rule.BallotCountInvariant f cand)
    (hneu : Rule.Neutral f) (hwf : Rule.WellFormed f k) :
    f (fullBallotProfile cand hne) = Committees (fullBallotProfile cand hne) k := by
  classical
  let P := fullBallotProfile cand hne
  have hPcand : P.candidates = cand := by
    simpa [P] using fullBallotProfile_candidates (cand := cand) (hne := hne)
  have hPvec : profileVectorRat P = ballotVectorOneQ cand := by
    simpa [P] using profileVectorRat_fullBallotProfile (cand := cand) hne
  have hnonempty : (f P).Nonempty := (hwf P).1
  rcases hnonempty with ⟨W0, hW0⟩
  have hW0comm : IsCommittee P k W0 := (hwf P).2 W0 hW0
  have hsubset : f P ⊆ Committees P k := by
    intro W hW
    rcases (hwf P).2 W hW with ⟨hWsub, hWcard⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWsub, hWcard⟩
  have hsubset' : Committees P k ⊆ f P := by
    intro W hW
    have hWcomm : IsCommittee P k W := by
      rcases Finset.mem_filter.mp hW with ⟨hWsub, hWcard⟩
      exact ⟨Finset.mem_powerset.mp hWsub, hWcard⟩
    have hWsub : W ⊆ cand := by
      simpa [hPcand] using hWcomm.1
    have hWcard : W.card = k := hWcomm.2
    have hW0sub : W0 ⊆ cand := by
      simpa [hPcand] using hW0comm.1
    have hW0card : W0.card = k := hW0comm.2
    obtain ⟨τ, hτW, hτcand⟩ :=
      exists_perm_map_committee cand W0 W hW0sub hWsub (by simpa [hW0card, hWcard])
    have hvec :
        profileVectorRat (Profile.permuteCandidates τ P) = profileVectorRat P := by
      have hvec' := permuteVector_profileVectorRat (τ := τ) (P := P)
      have hperm : permuteVector τ (profileVectorRat P) = profileVectorRat P := by
        simpa [hPvec] using permuteVector_ballotVectorOne (cand := cand) (τ := τ) hτcand
      simpa [hperm] using hvec'
    have hpermCand : (Profile.permuteCandidates τ P).candidates = cand := by
      simp [Profile.permuteCandidates, hPcand, hτcand]
    have hperm :
        f (Profile.permuteCandidates τ P) = f P := by
      exact hbc _ _ hpermCand hPcand hvec
    have hWmem : W ∈ f (Profile.permuteCandidates τ P) := by
      have hmem' : W ∈ Profile.permuteCommittees τ (f P) := by
        have hmem'' : permuteCommittee τ W0 ∈ Profile.permuteCommittees τ (f P) :=
          Finset.mem_image_of_mem _ hW0
        simpa [hτW] using hmem''
      simpa [hneu P τ] using hmem'
    simpa [hperm] using hWmem
  refine Finset.ext ?_
  intro W
  constructor
  · intro hW
    exact hsubset hW
  · intro hW
    exact hsubset' hW

lemma gNat_neutral (f : Rule ℕ C) (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) (τ : Equiv.Perm C)
    (hbc : Rule.BallotCountInvariant f cand) (hneu : Rule.Neutral f) :
    gNat f (cand.image τ) (permuteVectorNat τ v)
        (permuteVectorNat_zero (cand := cand) (τ := τ) (v := v) hzero)
        (permuteVectorNat_pos (cand := cand) (τ := τ) (v := v) hpos) =
      permuteCommittees τ (gNat f cand v hzero hpos) := by
  classical
  let P := profileOfNatVector cand v hzero hpos
  let P' := profileOfNatVector (cand.image τ) (permuteVectorNat τ v)
    (permuteVectorNat_zero (cand := cand) (τ := τ) (v := v) hzero)
    (permuteVectorNat_pos (cand := cand) (τ := τ) (v := v) hpos)
  have hvecP : profileVectorRat P = fun A => (v A : ℚ) := by
    simpa [P] using
      (profileOfNatVector_vector (cand := cand) (v := v) (hzero := hzero) (hpos := hpos))
  have hvecP' : profileVectorRat P' = fun A => (permuteVectorNat τ v A : ℚ) := by
    simpa [P'] using
      (profileOfNatVector_vector (cand := cand.image τ) (v := permuteVectorNat τ v)
        (hzero := permuteVectorNat_zero (cand := cand) (τ := τ) (v := v) hzero)
        (hpos := permuteVectorNat_pos (cand := cand) (τ := τ) (v := v) hpos))
  have hperm : profileVectorRat (Profile.permuteCandidates τ P) = profileVectorRat P' := by
    have hperm' := permuteVector_profileVectorRat (τ := τ) (P := P)
    have hpermVec :
        permuteVector τ (profileVectorRat P) = fun A => (permuteVectorNat τ v A : ℚ) := by
      funext A
      simp [permuteVector, permuteVectorNat, hvecP]
    simpa [hpermVec, hvecP'] using hperm'
  have hbcτ : Rule.BallotCountInvariant f (cand.image τ) :=
    Rule.BallotCountInvariant.image (f := f) (cand := cand) (τ := τ) hbc hneu
  have hbc' : f (Profile.permuteCandidates τ P) = f P' := by
    have hPcand : (Profile.permuteCandidates τ P).candidates = cand.image τ := by
      simp [Profile.permuteCandidates, P,
        profileOfNatVector_candidates (cand := cand) (v := v) (hzero := hzero) (hpos := hpos)]
    have hP'cand : P'.candidates = cand.image τ := by
      simpa [P'] using profileOfNatVector_candidates (cand := cand.image τ)
        (v := permuteVectorNat τ v)
        (hzero := permuteVectorNat_zero (cand := cand) (τ := τ) (v := v) hzero)
        (hpos := permuteVectorNat_pos (cand := cand) (τ := τ) (v := v) hpos)
    exact hbcτ _ _ hPcand hP'cand hperm
  have hneu' : f (Profile.permuteCandidates τ P) = permuteCommittees τ (f P) := hneu _ _
  have hEq : f P' = permuteCommittees τ (f P) := by
    exact hbc'.symm.trans hneu'
  simpa [gNat, P, P'] using hEq


/-- Integer vectors that can be written as a natural vector minus `ℓ` copies of `1`. -/
structure IntRep (cand : Finset C) (z : VectorZ C) where
  v : Finset C → ℕ
  ℓ : ℕ
  hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0
  hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A
  eqn : z = fun A => (v A : ℤ) - (ℓ : ℤ) * ballotVectorOneZ cand A

def IntRep.permute (cand : Finset C) (τ : Equiv.Perm C) {z : VectorZ C}
    (rep : IntRep cand z) : IntRep (cand.image τ) (permuteVectorZ τ z) := by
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

noncomputable def gInt (f : Rule ℕ C) (cand : Finset C) (z : VectorZ C)
    (hrep : IntRep cand z) : Finset (Finset C) :=
  gNat f cand hrep.v hrep.hzero hrep.hpos

lemma gInt_nonempty (f : Rule ℕ C) (cand : Finset C) (z : VectorZ C)
    (rep : IntRep cand z) (k : ℕ) (hwf : Rule.WellFormed f k) :
    (gInt f cand z rep).Nonempty := by
  exact gNat_nonempty (f := f) (cand := cand) (v := rep.v) (hzero := rep.hzero)
    (hpos := rep.hpos) (k := k) hwf

lemma gInt_committee (f : Rule ℕ C) (cand : Finset C) (z : VectorZ C)
    (rep : IntRep cand z) (k : ℕ) (hwf : Rule.WellFormed f k) {W : Finset C}
    (hW : W ∈ gInt f cand z rep) :
    W ⊆ cand ∧ W.card = k := by
  exact gNat_committee (f := f) (cand := cand) (v := rep.v) (hzero := rep.hzero)
    (hpos := rep.hpos) (k := k) hwf hW

lemma gInt_neutral (f : Rule ℕ C) (cand : Finset C) (z : VectorZ C)
    (rep : IntRep cand z) (τ : Equiv.Perm C)
    (hbc : Rule.BallotCountInvariant f cand) (hneu : Rule.Neutral f) :
    gInt f (cand.image τ) (permuteVectorZ τ z) (IntRep.permute cand τ rep) =
      permuteCommittees τ (gInt f cand z rep) := by
  simpa [gInt, IntRep.permute] using
    (gNat_neutral (f := f) (cand := cand) (v := rep.v) (hzero := rep.hzero)
      (hpos := rep.hpos) (τ := τ) (hbc := hbc) (hneu := hneu))

lemma IntRep.exists_of_support (cand : Finset C) (z : VectorZ C)
  (hzero : IsBallotVector cand z) (hne : (ballotSpaceC cand).Nonempty) :
  Nonempty (IntRep cand z) := by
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

/-- A useful shorthand for adding `ℓ` copies of the all-ones ballot vector. -/
def addBallotOnes (cand : Finset C) (v : Finset C → ℕ) (ℓ : ℕ) : Finset C → ℕ :=
  fun A => v A + ℓ * ballotVectorOne cand A

lemma addBallotOnes_zero (cand : Finset C) (v : Finset C → ℕ)
    (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0) (ℓ : ℕ) :
    ∀ A, A ∉ ballotSpaceC cand → addBallotOnes cand v ℓ A = 0 := by
  intro A hA
  simp [addBallotOnes, ballotVectorOne_zero cand hA, hzero A hA]

lemma addBallotOnes_pos (cand : Finset C) (v : Finset C → ℕ)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) (ℓ : ℕ) :
    ∃ A ∈ ballotSpaceC cand, 0 < addBallotOnes cand v ℓ A := by
  rcases hpos with ⟨A, hA, hApos⟩
  refine ⟨A, hA, ?_⟩
  have hAone : ballotVectorOne cand A = 1 := by simp [ballotVectorOne, hA]
  simp [addBallotOnes, hAone, Nat.add_pos_left hApos]

def scaleBallots (v : Finset C → ℕ) (n : ℕ) : Finset C → ℕ :=
  fun A => n * v A

def addBallots (v1 v2 : Finset C → ℕ) : Finset C → ℕ :=
  fun A => v1 A + v2 A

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

lemma gNat_consistent (f : Rule ℕ C) (cand : Finset C) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hbc : Rule.BallotCountInvariant f cand)
    (v1 v2 : Finset C → ℕ)
    (hzero1 : ∀ A, A ∉ ballotSpaceC cand → v1 A = 0)
    (hpos1 : ∃ A ∈ ballotSpaceC cand, 0 < v1 A)
    (hzero2 : ∀ A, A ∉ ballotSpaceC cand → v2 A = 0)
    (hpos2 : ∃ A ∈ ballotSpaceC cand, 0 < v2 A)
    (hinter : (gNat f cand v1 hzero1 hpos1 ∩ gNat f cand v2 hzero2 hpos2).Nonempty) :
    gNat f cand (addBallots v1 v2)
        (addBallots_zero cand v1 v2 hzero1 hzero2)
        (addBallots_pos cand v1 v2 hpos1) =
      gNat f cand v1 hzero1 hpos1 ∩ gNat f cand v2 hzero2 hpos2 := by
  classical
  let P1 : Profile ℕ C := profileOfNatVector cand v1 hzero1 hpos1
  let P2 : Profile ℕ C := profileOfNatVector cand v2 hzero2 hpos2
  have hcand : P1.candidates = P2.candidates := by
    simp [P1, P2, profileOfNatVector_candidates]
  have hvecsum :
      profileVectorRat (sumDisjointify P1 P2 hcand) =
        fun A => (addBallots v1 v2 A : ℚ) := by
    have hsum := profileVectorRat_sumDisjointify (P := P1) (Q := P2) (hcand := hcand)
    funext A
    have hA := congrArg (fun f => f A) hsum
    simp [P1, P2, addBallots, profileOfNatVector_vector, hA]
  have hvecsum' :
      profileVectorRat (sumDisjointify P1 P2 hcand) =
        profileVectorRat
          (profileOfNatVector cand (addBallots v1 v2)
            (addBallots_zero cand v1 v2 hzero1 hzero2)
            (addBallots_pos cand v1 v2 hpos1)) := by
    funext A
    have hA := congrArg (fun f => f A) hvecsum
    have hA' :=
      congrArg (fun f => f A)
        (profileOfNatVector_vector (cand := cand) (v := addBallots v1 v2)
          (hzero := addBallots_zero cand v1 v2 hzero1 hzero2)
          (hpos := addBallots_pos cand v1 v2 hpos1))
    exact hA.trans hA'.symm
  have hsumCand : (sumDisjointify P1 P2 hcand).candidates = cand := by
    simp [sumDisjointify, P1, profileOfNatVector_candidates]
  have hsumVecCand :
      (profileOfNatVector cand (addBallots v1 v2)
        (addBallots_zero cand v1 v2 hzero1 hzero2)
        (addBallots_pos cand v1 v2 hpos1)).candidates = cand := by
    simpa using
      profileOfNatVector_candidates (cand := cand) (v := addBallots v1 v2)
        (hzero := addBallots_zero cand v1 v2 hzero1 hzero2)
        (hpos := addBallots_pos cand v1 v2 hpos1)
  have hbc' := hbc _ _ hsumCand hsumVecCand hvecsum'
  have hperm : f (disjointify P1 P2) = f P2 := by
    have hperm' := hanon P2 (disjointifyPerm P1 P2)
    simpa [disjointify] using hperm'
  have hnonempty : (f P1 ∩ f (disjointify P1 P2)).Nonempty := by
    have hnonempty' : (f P1 ∩ f P2).Nonempty := by
      simpa [gNat, P1, P2] using hinter
    simpa [hperm] using hnonempty'
  have hcand' : P1.candidates = (disjointify P1 P2).candidates := by
    simpa [disjointify] using hcand
  have hcons' :=
    hcons P1 (disjointify P1 P2) hcand'
      (disjointify_disjoint P1 P2) hnonempty
  have hcons'' :
      f (sumDisjointify P1 P2 hcand) = f P1 ∩ f (disjointify P1 P2) := by
    simpa [sumDisjointify] using hcons'
  have hcons''' :
      f (sumDisjointify P1 P2 hcand) = f P1 ∩ f P2 := by
    simpa [hperm] using hcons''
  have hsumEq :
      f (sumDisjointify P1 P2 hcand) =
        gNat f cand (addBallots v1 v2)
          (addBallots_zero cand v1 v2 hzero1 hzero2)
          (addBallots_pos cand v1 v2 hpos1) := by
    simpa [gNat] using hbc'
  have hsumEq' := hsumEq.symm.trans hcons'''
  simpa [gNat, P1, P2] using hsumEq'

lemma gNat_addBallotOnes (f : Rule ℕ C) (cand : Finset C) (k : ℕ)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (v : Finset C → ℕ) (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) (ℓ : ℕ) :
    gNat f cand (addBallotOnes cand v ℓ)
        (addBallotOnes_zero cand v hzero ℓ)
        (addBallotOnes_pos cand v hpos ℓ) =
      gNat f cand v hzero hpos := by
  classical
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hvec0 :
        profileVectorRat
            (profileOfNatVector cand (addBallotOnes cand v 0)
              (addBallotOnes_zero cand v hzero 0)
              (addBallotOnes_pos cand v hpos 0)) =
          profileVectorRat (profileOfNatVector cand v hzero hpos) := by
      funext A
      have hA :=
        congrArg (fun f => f A)
          (profileOfNatVector_vector (cand := cand) (v := addBallotOnes cand v 0)
            (hzero := addBallotOnes_zero cand v hzero 0)
            (hpos := addBallotOnes_pos cand v hpos 0))
      have hA' :=
        congrArg (fun f => f A)
          (profileOfNatVector_vector (cand := cand) (v := v)
            (hzero := hzero) (hpos := hpos))
      have hA'' : (addBallotOnes cand v 0 A : ℚ) = (v A : ℚ) := by
        simp [addBallotOnes]
      exact hA.trans (hA''.trans hA'.symm)
    have hP0cand :
        (profileOfNatVector cand (addBallotOnes cand v 0)
          (addBallotOnes_zero cand v hzero 0)
          (addBallotOnes_pos cand v hpos 0)).candidates = cand := by
      simpa using
        profileOfNatVector_candidates (cand := cand) (v := addBallotOnes cand v 0)
          (hzero := addBallotOnes_zero cand v hzero 0)
          (hpos := addBallotOnes_pos cand v hpos 0)
    have hPvcand :
        (profileOfNatVector cand v hzero hpos).candidates = cand := by
      simpa using
        profileOfNatVector_candidates (cand := cand) (v := v)
          (hzero := hzero) (hpos := hpos)
    have hbc0 := hbc _ _ hP0cand hPvcand hvec0
    simpa [gNat] using hbc0
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
  let Pv : Profile ℕ C := profileOfNatVector cand v hzero hpos
  let Pfull : Profile ℕ C := fullBallotProfile cand hne
  have hPvCand : Pv.candidates = cand := by
    simpa [Pv] using profileOfNatVector_candidates (cand := cand) (v := v)
      (hzero := hzero) (hpos := hpos)
  have hPfullCand : Pfull.candidates = cand := by
    simpa [Pfull] using fullBallotProfile_candidates (cand := cand) (hne := hne)
  have hfull :
      f Pfull = Committees Pfull k := by
    simpa [Pfull] using
      fullBallotProfile_winners (f := f) (cand := cand) (k := k)
        hne hbc hneu hwf
  have hdup : ∀ n, f (duplicateProfileDisjoint Pfull n) =
      Committees (duplicateProfileDisjoint Pfull n) k := by
    intro n
    refine Finset.ext ?_
    intro W
    constructor
    · intro hW
      rcases (hwf _).2 W hW with ⟨hWsub, hWcard⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWsub, hWcard⟩
    · intro hW
      have hWfull : W ∈ f Pfull := by
        have hWfull' : W ∈ Committees Pfull k := by
          simpa [Committees, duplicateProfileDisjoint_candidates, hPfullCand] using hW
        simpa [hfull] using hWfull'
      exact winner_duplicateProfileDisjoint (f := f) hanon hcons Pfull W hWfull n
  let Pfullℓ : Profile ℕ C := duplicateProfileDisjoint Pfull (ℓ - 1)
  have hPfullℓCand : Pfullℓ.candidates = cand := by
    simpa [Pfullℓ, hPfullCand] using
      (duplicateProfileDisjoint_candidates (P := Pfull) (n := ℓ - 1))
  have hfullℓ :
      f Pfullℓ = Committees Pfullℓ k := by
    simpa [Pfullℓ] using hdup (ℓ - 1)
  have hPvvec : profileVectorRat Pv = fun A => (v A : ℚ) := by
    simpa [Pv] using
      (profileOfNatVector_vector (cand := cand) (v := v) (hzero := hzero) (hpos := hpos))
  have hPfullvec : profileVectorRat Pfull = ballotVectorOneQ cand := by
    simpa [Pfull] using profileVectorRat_fullBallotProfile (cand := cand) hne
  have hPfullℓvec :
      profileVectorRat Pfullℓ = fun A => ((ℓ : ℕ) : ℚ) * ballotVectorOneQ cand A := by
    have hdup' := profileVectorRat_duplicateProfileDisjoint (P := Pfull) (n := ℓ - 1)
    funext A
    have hA := congrArg (fun f => f A) hdup'
    have hNat : (ℓ - 1 + 1 : ℕ) = ℓ := by
      exact Nat.sub_add_cancel (Nat.succ_le_iff.mpr hℓpos)
    simpa [Pfullℓ, hPfullvec, hNat] using hA
  have hcand : Pv.candidates = Pfullℓ.candidates := by
    simpa [hPvCand, hPfullℓCand]
  have hsumvec :
      profileVectorRat (sumDisjointify Pv Pfullℓ (hcand := hcand)) =
        fun A => (v A : ℚ) + (ℓ : ℚ) * ballotVectorOneQ cand A := by
    have hsum :=
      profileVectorRat_sumDisjointify (P := Pv) (Q := Pfullℓ)
        (hcand := hcand)
    funext A
    have hsumA := congrArg (fun f => f A) hsum
    simp [hPvvec, hPfullℓvec] at hsumA
    simpa using hsumA
  have hvecsum :
      profileVectorRat (sumDisjointify Pv Pfullℓ (hcand := hcand)) =
        fun A => (addBallotOnes cand v ℓ A : ℚ) := by
    funext A
    have hsumA := congrArg (fun f => f A) hsumvec
    simp [addBallotOnes, ballotVectorOneQ, hsumA]
  have hvecsum' :
      profileVectorRat (sumDisjointify Pv Pfullℓ (hcand := hcand)) =
        profileVectorRat
          (profileOfNatVector cand (addBallotOnes cand v ℓ)
            (addBallotOnes_zero cand v hzero ℓ)
            (addBallotOnes_pos cand v hpos ℓ)) := by
    funext A
    have hA := congrArg (fun f => f A) hvecsum
    have hA' :=
      congrArg (fun f => f A)
        (profileOfNatVector_vector (cand := cand) (v := addBallotOnes cand v ℓ)
          (hzero := addBallotOnes_zero cand v hzero ℓ)
          (hpos := addBallotOnes_pos cand v hpos ℓ))
    exact hA.trans hA'.symm
  have hsumEq :
      f (sumDisjointify Pv Pfullℓ (hcand := hcand)) =
        gNat f cand (addBallotOnes cand v ℓ)
          (addBallotOnes_zero cand v hzero ℓ)
          (addBallotOnes_pos cand v hpos ℓ) := by
    have hsumCand : (sumDisjointify Pv Pfullℓ (hcand := hcand)).candidates = cand := by
      simp [sumDisjointify, Pv, profileOfNatVector_candidates]
    have haddCand :
        (profileOfNatVector cand (addBallotOnes cand v ℓ)
          (addBallotOnes_zero cand v hzero ℓ)
          (addBallotOnes_pos cand v hpos ℓ)).candidates = cand := by
      simpa using
        profileOfNatVector_candidates (cand := cand) (v := addBallotOnes cand v ℓ)
          (hzero := addBallotOnes_zero cand v hzero ℓ)
          (hpos := addBallotOnes_pos cand v hpos ℓ)
    have hbc' := hbc _ _ hsumCand haddCand hvecsum'
    simpa [gNat] using hbc'
  have hnonempty : (f Pv ∩ f Pfullℓ).Nonempty := by
    rcases (hwf Pv).1 with ⟨W, hW⟩
    have hWcomm : W ∈ Committees Pfullℓ k := by
      rcases (hwf Pv).2 W hW with ⟨hWsub, hWcard⟩
      have hWsub' : W ⊆ Pfullℓ.candidates := by
        simpa [hPvCand, hPfullℓCand] using hWsub
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWsub', hWcard⟩
    have hWfull : W ∈ f Pfullℓ := by
      simpa [hfullℓ] using hWcomm
    exact ⟨W, Finset.mem_inter.mpr ⟨hW, hWfull⟩⟩
  have hcand' : Pv.candidates = (disjointify Pv Pfullℓ).candidates := by
    simp [disjointify, Profile.permuteVoters, hPvCand, hPfullℓCand]
  have hperm : f (disjointify Pv Pfullℓ) = f Pfullℓ := by
    have hperm' := hanon Pfullℓ (disjointifyPerm Pv Pfullℓ)
    simpa [disjointify] using hperm'
  have hnonempty' : (f Pv ∩ f (disjointify Pv Pfullℓ)).Nonempty := by
    simpa [hperm] using hnonempty
  have hcons' :=
    hcons Pv (disjointify Pv Pfullℓ) hcand' (disjointify_disjoint Pv Pfullℓ) hnonempty'
  have hWset :
      f (sumDisjointify Pv Pfullℓ (hcand := hcand)) = f Pv := by
    have hcons'' :
        f (sumDisjointify Pv Pfullℓ (hcand := hcand)) =
          f Pv ∩ f Pfullℓ := by
      simpa [sumDisjointify, hperm] using hcons'
    have hsubsetPv : f Pv ⊆ f Pfullℓ := by
      intro W hW
      have hWcomm : W ∈ Committees Pfullℓ k := by
        rcases (hwf Pv).2 W hW with ⟨hWsub, hWcard⟩
        have hWsub' : W ⊆ Pfullℓ.candidates := by
          simpa [hPvCand, hPfullℓCand] using hWsub
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWsub', hWcard⟩
      simpa [hfullℓ] using hWcomm
    have hWset' : f Pv ∩ f Pfullℓ = f Pv := by
      ext W
      constructor
      · intro hW
        exact (Finset.mem_inter.mp hW).1
      · intro hW
        exact Finset.mem_inter.mpr ⟨hW, hsubsetPv hW⟩
    simpa [hcons'', hWset'] using hcons''
  simpa [hsumEq, Pv] using hWset

lemma winner_duplicateProfileDisjoint_eq (f : Rule ℕ C) (k : ℕ) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hwf : Rule.WellFormed f k) (P : Profile ℕ C) :
    ∀ n, f (duplicateProfileDisjoint P n) = f P
  | 0 => rfl
  | n + 1 => by
      have ih := winner_duplicateProfileDisjoint_eq (f := f) (k := k) hanon hcons hwf P n
      have hperm :
          f (disjointify P (duplicateProfileDisjoint P n)) =
            f (duplicateProfileDisjoint P n) := by
        have hperm' :=
          hanon (duplicateProfileDisjoint P n)
            (disjointifyPerm P (duplicateProfileDisjoint P n))
        simpa [disjointify] using hperm'
      have hnonempty : (f P ∩ f (disjointify P (duplicateProfileDisjoint P n))).Nonempty := by
        rcases (hwf P).1 with ⟨W, hW⟩
        have hWdup : W ∈ f (duplicateProfileDisjoint P n) := by
          simpa [ih] using hW
        have hWdis : W ∈ f (disjointify P (duplicateProfileDisjoint P n)) := by
          simpa [hperm] using hWdup
        exact ⟨W, Finset.mem_inter.mpr ⟨hW, hWdis⟩⟩
      have hcand :
          P.candidates = (disjointify P (duplicateProfileDisjoint P n)).candidates := by
        change P.candidates = (duplicateProfileDisjoint P n).candidates
        exact (duplicateProfileDisjoint_candidates (P := P) n).symm
      have hcons' :=
        hcons P (disjointify P (duplicateProfileDisjoint P n))
          hcand
          (disjointify_disjoint P (duplicateProfileDisjoint P n)) hnonempty
      have hsubset :
          f P ∩ f (disjointify P (duplicateProfileDisjoint P n)) = f P := by
        ext W
        constructor
        · intro hW
          exact (Finset.mem_inter.mp hW).1
        · intro hW
          have hWdup : W ∈ f (duplicateProfileDisjoint P n) := by
            simpa [ih] using hW
          have hWdis : W ∈ f (disjointify P (duplicateProfileDisjoint P n)) := by
            simpa [hperm] using hWdup
          exact Finset.mem_inter.mpr ⟨hW, hWdis⟩
      have hcons'' :
          f (duplicateProfileDisjoint P (n + 1)) =
            f P ∩ f (disjointify P (duplicateProfileDisjoint P n)) := by
        simpa [duplicateProfileDisjoint_succ, sumDisjointify] using hcons'
      simpa [hsubset] using hcons''

lemma gNat_natScale (f : Rule ℕ C) (cand : Finset C) (k : ℕ)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (v : Finset C → ℕ) (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
    (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A) (n : ℕ) (hn : 0 < n) :
    gNat f cand (scaleBallots v n)
        (scaleBallots_zero cand v n hzero)
        (scaleBallots_pos cand v n hn hpos) =
      gNat f cand v hzero hpos := by
  classical
  let Pv : Profile ℕ C := profileOfNatVector cand v hzero hpos
  have hPvvec : profileVectorRat Pv = fun A => (v A : ℚ) := by
    simpa [Pv] using
      (profileOfNatVector_vector (cand := cand) (v := v) (hzero := hzero) (hpos := hpos))
  have hscaled :
      profileVectorRat (duplicateProfileDisjoint Pv (n - 1)) =
        fun A => (n : ℚ) * (v A : ℚ) := by
    have hdup := profileVectorRat_duplicateProfileDisjoint (P := Pv) (n := n - 1)
    funext A
    have hA := congrArg (fun f => f A) hdup
    have hn' : (n - 1 + 1 : ℕ) = n := by
      exact Nat.sub_add_cancel (Nat.succ_le_iff.mpr hn)
    simpa [hPvvec, hn'] using hA
  have hvec :
      profileVectorRat
          (profileOfNatVector cand (scaleBallots v n)
            (scaleBallots_zero cand v n hzero)
            (scaleBallots_pos cand v n hn hpos)) =
        profileVectorRat (duplicateProfileDisjoint Pv (n - 1)) := by
    funext A
    have hA :=
      congrArg (fun f => f A)
        (profileOfNatVector_vector (cand := cand) (v := scaleBallots v n)
          (hzero := scaleBallots_zero cand v n hzero)
          (hpos := scaleBallots_pos cand v n hn hpos))
    have hA' := congrArg (fun f => f A) hscaled
    have hA'' : (scaleBallots v n A : ℚ) = (n : ℚ) * (v A : ℚ) := by
      simp [scaleBallots, Nat.cast_mul]
    calc
      profileVectorRat
          (profileOfNatVector cand (scaleBallots v n)
            (scaleBallots_zero cand v n hzero)
            (scaleBallots_pos cand v n hn hpos)) A
          = (scaleBallots v n A : ℚ) := hA
      _ = (n : ℚ) * (v A : ℚ) := hA''
      _ = profileVectorRat (duplicateProfileDisjoint Pv (n - 1)) A := by
            simpa using hA'.symm
  have hscaleCand :
      (profileOfNatVector cand (scaleBallots v n)
        (scaleBallots_zero cand v n hzero)
        (scaleBallots_pos cand v n hn hpos)).candidates = cand := by
    simpa using
      profileOfNatVector_candidates (cand := cand) (v := scaleBallots v n)
        (hzero := scaleBallots_zero cand v n hzero)
        (hpos := scaleBallots_pos cand v n hn hpos)
  have hdupCand : (duplicateProfileDisjoint Pv (n - 1)).candidates = cand := by
    calc
      (duplicateProfileDisjoint Pv (n - 1)).candidates = Pv.candidates := by
        simpa using (duplicateProfileDisjoint_candidates (P := Pv) (n := n - 1))
      _ = cand := by
        simpa [Pv] using
          profileOfNatVector_candidates (cand := cand) (v := v) (hzero := hzero) (hpos := hpos)
  have hbc' := hbc _ _ hscaleCand hdupCand hvec
  have hdupEq :=
    winner_duplicateProfileDisjoint_eq (f := f) (k := k) hanon hcons hwf Pv (n - 1)
  simpa [gNat, Pv, hdupEq] using hbc'

def scaleVectorZ (n : ℕ) (z : VectorZ C) : VectorZ C :=
  fun A => (n : ℤ) * z A

def IntRep.scale (cand : Finset C) (z : VectorZ C) (rep : IntRep cand z)
    (n : ℕ) (hn : 0 < n) :
    IntRep cand (scaleVectorZ (C := C) n z) := by
  classical
  rcases rep with ⟨v, ℓ, hzero, hpos, hz⟩
  refine ⟨scaleBallots v n, n * ℓ, ?_, ?_, ?_⟩
  · intro A hA
    simp [scaleBallots, hzero A hA]
  · rcases hpos with ⟨A, hA, hApos⟩
    exact ⟨A, hA, Nat.mul_pos hn hApos⟩
  · funext A
    have hzA := congrArg (fun f => f A) hz
    simp [scaleVectorZ, scaleBallots, hzA, mul_sub, mul_assoc, ballotVectorOneZ]

def IntRep.add (cand : Finset C) {z1 z2 : VectorZ C} (rep1 : IntRep cand z1)
    (rep2 : IntRep cand z2) : IntRep cand (z1 + z2) := by
  classical
  rcases rep1 with ⟨v1, ℓ1, hzero1, hpos1, hz1⟩
  rcases rep2 with ⟨v2, ℓ2, hzero2, hpos2, hz2⟩
  refine ⟨fun A => v1 A + v2 A, ℓ1 + ℓ2, ?_, ?_, ?_⟩
  · intro A hA
    simp [hzero1 A hA, hzero2 A hA]
  · rcases hpos1 with ⟨A, hA, hApos⟩
    have hpos : 0 < v1 A + v2 A :=
      lt_of_lt_of_le hApos (Nat.le_add_right _ _)
    exact ⟨A, hA, hpos⟩
  · funext A
    have hz1A := congrArg (fun f => f A) hz1
    have hz2A := congrArg (fun f => f A) hz2
    simp [hz1A, hz2A, add_mul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

lemma gInt_natScale (f : Rule ℕ C) (cand : Finset C) (k : ℕ) (z : VectorZ C)
    (rep : IntRep cand z) (n : ℕ) (hn : 0 < n)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gInt f cand (scaleVectorZ (C := C) n z)
        (IntRep.scale (cand := cand) (z := z) rep n hn) =
      gInt f cand z rep := by
  classical
  rcases rep with ⟨v, ℓ, hzero, hpos, hz⟩
  have hscale :=
    gNat_natScale (f := f) (cand := cand) (k := k) (hanon := hanon)
      (hcons := hcons) (hbc := hbc) (hwf := hwf) (v := v) (hzero := hzero)
      (hpos := hpos) (n := n) (hn := hn)
  simpa [gInt, scaleVectorZ, scaleBallots, IntRep.scale, hz, hzero, hpos,
    scaleBallots_zero, scaleBallots_pos] using hscale

lemma gInt_consistent (f : Rule ℕ C) (cand : Finset C) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hbc : Rule.BallotCountInvariant f cand)
    {z1 z2 : VectorZ C} (rep1 : IntRep cand z1) (rep2 : IntRep cand z2)
    (hinter : (gInt f cand z1 rep1 ∩ gInt f cand z2 rep2).Nonempty) :
    gInt f cand (z1 + z2) (IntRep.add cand rep1 rep2) =
      gInt f cand z1 rep1 ∩ gInt f cand z2 rep2 := by
  classical
  rcases rep1 with ⟨v1, ℓ1, hzero1, hpos1, hz1⟩
  rcases rep2 with ⟨v2, ℓ2, hzero2, hpos2, hz2⟩
  have hinter' :
      (gNat f cand v1 hzero1 hpos1 ∩ gNat f cand v2 hzero2 hpos2).Nonempty := by
    simpa [gInt] using hinter
  have hcons' :=
    gNat_consistent (f := f) (cand := cand) (hanon := hanon) (hcons := hcons) (hbc := hbc)
      (v1 := v1) (v2 := v2) (hzero1 := hzero1) (hpos1 := hpos1)
      (hzero2 := hzero2) (hpos2 := hpos2) hinter'
  simpa [gInt, IntRep.add, addBallots, hz1, hz2] using hcons'

lemma gInt_eq_of_rep (f : Rule ℕ C) (cand : Finset C) (z : VectorZ C)
    (rep1 rep2 : IntRep cand z)
    (hshift :
      ∀ (v : Finset C → ℕ) (ℓ : ℕ)
        (hzero : ∀ A, A ∉ ballotSpaceC cand → v A = 0)
        (hpos : ∃ A ∈ ballotSpaceC cand, 0 < v A),
        gNat f cand (addBallotOnes cand v ℓ)
            (addBallotOnes_zero cand v hzero ℓ)
            (addBallotOnes_pos cand v hpos ℓ) =
          gNat f cand v hzero hpos) :
    gInt f cand z rep1 = gInt f cand z rep2 := by
  classical
  rcases rep1 with ⟨v1, ℓ1, hzero1, hpos1, hz1⟩
  rcases rep2 with ⟨v2, ℓ2, hzero2, hpos2, hz2⟩
  have hshift1 :
      gNat f cand (addBallotOnes cand v1 ℓ2)
          (addBallotOnes_zero cand v1 hzero1 ℓ2)
          (addBallotOnes_pos cand v1 hpos1 ℓ2) =
        gNat f cand v1 hzero1 hpos1 := by
    exact hshift v1 ℓ2 hzero1 hpos1
  have hshift2 :
      gNat f cand (addBallotOnes cand v2 ℓ1)
          (addBallotOnes_zero cand v2 hzero2 ℓ1)
          (addBallotOnes_pos cand v2 hpos2 ℓ1) =
        gNat f cand v2 hzero2 hpos2 := by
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
      gNat f cand (addBallotOnes cand v1 ℓ2)
          (addBallotOnes_zero cand v1 hzero1 ℓ2)
          (addBallotOnes_pos cand v1 hpos1 ℓ2) =
        gNat f cand (addBallotOnes cand v2 ℓ1)
          (addBallotOnes_zero cand v2 hzero2 ℓ1)
          (addBallotOnes_pos cand v2 hpos2 ℓ1) := by
    simpa [hEq]
  simpa [gInt, hshift1, hshift2] using hEq'

lemma gInt_eq_of_rep_full (f : Rule ℕ C) (cand : Finset C) (k : ℕ) (z : VectorZ C)
    (rep1 rep2 : IntRep cand z) (hne : (ballotSpaceC cand).Nonempty)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gInt f cand z rep1 = gInt f cand z rep2 := by
  refine gInt_eq_of_rep (f := f) (cand := cand) (z := z) rep1 rep2 ?_
  intro v ℓ hzero hpos
  exact gNat_addBallotOnes (f := f) (cand := cand) (k := k) (hne := hne)
    (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
    (v := v) (hzero := hzero) (hpos := hpos) (ℓ := ℓ)

structure RatRep (cand : Finset C) (q : Vector C) where
  z : VectorZ C
  ℓ : ℕ
  hℓ : 0 < ℓ
  hrep : IntRep cand z
  eqn : q = fun A => (z A : ℚ) / ℓ

def RatRep.permute (cand : Finset C) (τ : Equiv.Perm C) {q : Vector C}
    (rep : RatRep cand q) : RatRep (cand.image τ) (permuteVector τ q) := by
  classical
  rcases rep with ⟨z, ℓ, hℓ, hrep, hq⟩
  refine ⟨permuteVectorZ τ z, ℓ, hℓ, IntRep.permute cand τ hrep, ?_⟩
  funext A
  have hqA := congrArg (fun f => f (A.image τ.symm)) hq
  simpa [permuteVector, permuteVectorZ] using hqA

def scaleVectorQ (n : ℕ) (q : Vector C) : Vector C :=
  fun A => (n : ℚ) * q A

def RatRep.scale (cand : Finset C) {q : Vector C} (rep : RatRep cand q)
    (n : ℕ) (hn : 0 < n) : RatRep cand (scaleVectorQ n q) := by
  classical
  rcases rep with ⟨z, ℓ, hℓ, hrep, hq⟩
  refine ⟨scaleVectorZ (C := C) n z, ℓ, hℓ, ?_, ?_⟩
  · exact IntRep.scale (cand := cand) (z := z) hrep n hn
  · funext A
    have hqA := congrArg (fun f => f A) hq
    calc
      scaleVectorQ n q A = (n : ℚ) * q A := rfl
      _ = (n : ℚ) * ((z A : ℚ) / ℓ) := by simpa [hqA]
      _ = ((n : ℚ) * (z A : ℚ)) / ℓ := by
        simpa using (mul_div (n : ℚ) (z A : ℚ) (ℓ : ℚ))
      _ = (scaleVectorZ (C := C) n z A : ℚ) / ℓ := by
        simp [scaleVectorZ, Int.cast_mul, mul_comm]

def RatRep.add (cand : Finset C) {q1 q2 : Vector C} (rep1 : RatRep cand q1)
    (rep2 : RatRep cand q2) : RatRep cand (q1 + q2) := by
  classical
  rcases rep1 with ⟨z1, ℓ1, hℓ1, hrep1, hq1⟩
  rcases rep2 with ⟨z2, ℓ2, hℓ2, hrep2, hq2⟩
  let zSum : VectorZ C := scaleVectorZ (C := C) ℓ2 z1 + scaleVectorZ (C := C) ℓ1 z2
  have hrepSum : IntRep cand zSum :=
    IntRep.add cand
      (IntRep.scale (cand := cand) (z := z1) hrep1 ℓ2 hℓ2)
      (IntRep.scale (cand := cand) (z := z2) hrep2 ℓ1 hℓ1)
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

lemma RatRep.exists_of_support (cand : Finset C) (q : Vector C)
  (hzero : IsBallotVector cand q) (hne : (ballotSpaceC cand).Nonempty) :
  Nonempty (RatRep cand q) := by
  classical
  let s := ballotSpaceC cand
  let ℓ : ℕ := Finset.prod s (fun A => (q A).den)
  have hℓpos : 0 < ℓ := by
    refine Finset.prod_pos ?_
    intro A hA
    exact (q A).den_pos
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
    IntRep.exists_of_support (cand := cand) (z := z) (hzero := hz_zero) (hne := hne)
  exact ⟨⟨z, ℓ, hℓpos, hrep, hq⟩⟩

noncomputable def gRat (f : Rule ℕ C) (cand : Finset C) (q : Vector C)
    (hrep : RatRep cand q) : Finset (Finset C) :=
  gInt f cand hrep.z hrep.hrep

lemma gRat_nonempty (f : Rule ℕ C) (cand : Finset C) (q : Vector C)
    (rep : RatRep cand q) (k : ℕ) (hwf : Rule.WellFormed f k) :
    (gRat f cand q rep).Nonempty := by
  exact gInt_nonempty (f := f) (cand := cand) (z := rep.z) (rep := rep.hrep)
    (k := k) hwf

lemma gRat_committee (f : Rule ℕ C) (cand : Finset C) (q : Vector C)
    (rep : RatRep cand q) (k : ℕ) (hwf : Rule.WellFormed f k) {W : Finset C}
    (hW : W ∈ gRat f cand q rep) :
    W ⊆ cand ∧ W.card = k := by
  exact gInt_committee (f := f) (cand := cand) (z := rep.z) (rep := rep.hrep)
    (k := k) hwf hW

lemma gRat_neutral (f : Rule ℕ C) (cand : Finset C) (q : Vector C)
    (rep : RatRep cand q) (τ : Equiv.Perm C)
    (hbc : Rule.BallotCountInvariant f cand) (hneu : Rule.Neutral f) :
    gRat f (cand.image τ) (permuteVector τ q) (RatRep.permute cand τ rep) =
      permuteCommittees τ (gRat f cand q rep) := by
  classical
  rcases rep with ⟨z, ℓ, hℓ, hrep, hq⟩
  simpa [gRat, RatRep.permute] using
    (gInt_neutral (f := f) (cand := cand) (z := z) (rep := hrep)
      (τ := τ) (hbc := hbc) (hneu := hneu))

lemma gRat_eq_of_rep_full (f : Rule ℕ C) (cand : Finset C) (k : ℕ) (q : Vector C)
    (rep1 rep2 : RatRep cand q) (hne : (ballotSpaceC cand).Nonempty)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gRat f cand q rep1 = gRat f cand q rep2 := by
  classical
  rcases rep1 with ⟨z1, ℓ1, hℓ1, hrep1, hq1⟩
  rcases rep2 with ⟨z2, ℓ2, hℓ2, hrep2, hq2⟩
  have hℓ1' : (ℓ1 : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hℓ1)
  have hℓ2' : (ℓ2 : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hℓ2)
  have hscale1 :
      gInt f cand (scaleVectorZ (C := C) ℓ2 z1)
          (IntRep.scale (cand := cand) (z := z1) hrep1 ℓ2 hℓ2) =
        gInt f cand z1 hrep1 := by
    exact gInt_natScale (f := f) (cand := cand) (k := k) (z := z1)
      (rep := hrep1) (n := ℓ2) (hn := hℓ2) (hanon := hanon)
      (hcons := hcons) (hbc := hbc) (hwf := hwf)
  have hscale2 :
      gInt f cand (scaleVectorZ (C := C) ℓ1 z2)
          (IntRep.scale (cand := cand) (z := z2) hrep2 ℓ1 hℓ1) =
        gInt f cand z2 hrep2 := by
    exact gInt_natScale (f := f) (cand := cand) (k := k) (z := z2)
      (rep := hrep2) (n := ℓ1) (hn := hℓ1) (hanon := hanon)
      (hcons := hcons) (hbc := hbc) (hwf := hwf)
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
  let rep2' :
      IntRep cand (scaleVectorZ (C := C) ℓ2 z1) :=
    hEq ▸ (IntRep.scale (cand := cand) (z := z2) hrep2 ℓ1 hℓ1)
  have hEq'' :
      gInt f cand (scaleVectorZ (C := C) ℓ2 z1)
          (IntRep.scale (cand := cand) (z := z1) hrep1 ℓ2 hℓ2) =
        gInt f cand (scaleVectorZ (C := C) ℓ2 z1) rep2' := by
    exact gInt_eq_of_rep_full (f := f) (cand := cand) (k := k)
      (z := scaleVectorZ (C := C) ℓ2 z1)
      (rep1 := IntRep.scale (cand := cand) (z := z1) hrep1 ℓ2 hℓ2)
      (rep2 := rep2') (hne := hne) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hEq' :
      gInt f cand (scaleVectorZ (C := C) ℓ2 z1)
          (IntRep.scale (cand := cand) (z := z1) hrep1 ℓ2 hℓ2) =
        gInt f cand (scaleVectorZ (C := C) ℓ1 z2)
          (IntRep.scale (cand := cand) (z := z2) hrep2 ℓ1 hℓ1) := by
    rw [hEq'']
    congr 1
    · dsimp [rep2']
      have lem {α : Sort _} {a b : α} (h : a = b) {P : α → Sort _} (x : P b) : HEq (h ▸ x) x := by
        cases h; rfl
      exact lem hEq _
  simpa [gRat, hscale1, hscale2] using hEq'

lemma gRat_natScale (f : Rule ℕ C) (cand : Finset C) (k : ℕ) (q : Vector C)
    (rep : RatRep cand q) (n : ℕ) (hn : 0 < n)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gRat f cand (scaleVectorQ n q) (RatRep.scale cand rep n hn) = gRat f cand q rep := by
  classical
  rcases rep with ⟨z, ℓ, hℓ, hrep, hq⟩
  simpa [gRat, RatRep.scale, scaleVectorQ] using
    (gInt_natScale (f := f) (cand := cand) (k := k) (z := z)
      (rep := hrep) (n := n) (hn := hn) (hanon := hanon) (hcons := hcons)
      (hbc := hbc) (hwf := hwf))

lemma gRat_consistent (f : Rule ℕ C) (cand : Finset C) (k : ℕ)
    (q1 q2 : Vector C) (rep1 : RatRep cand q1) (rep2 : RatRep cand q2)
    (repSum : RatRep cand (q1 + q2)) (hne : (ballotSpaceC cand).Nonempty)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hinter : (gRat f cand q1 rep1 ∩ gRat f cand q2 rep2).Nonempty) :
    gRat f cand (q1 + q2) repSum = gRat f cand q1 rep1 ∩ gRat f cand q2 rep2 := by
  classical
  let repSum' := RatRep.add cand rep1 rep2
  have hrepSum :
      gRat f cand (q1 + q2) repSum = gRat f cand (q1 + q2) repSum' := by
    have hEq :=
      gRat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := q1 + q2)
        (rep1 := repSum) (rep2 := repSum') (hne := hne) (hanon := hanon) (hcons := hcons)
        (hneu := hneu) (hbc := hbc) (hwf := hwf)
    simpa using hEq
  rcases rep1 with ⟨z1, ℓ1, hℓ1, hrep1, hq1⟩
  rcases rep2 with ⟨z2, ℓ2, hℓ2, hrep2, hq2⟩
  have hinter' :
      (gInt f cand (scaleVectorZ (C := C) ℓ2 z1)
          (IntRep.scale (cand := cand) (z := z1) hrep1 ℓ2 hℓ2) ∩
        gInt f cand (scaleVectorZ (C := C) ℓ1 z2)
          (IntRep.scale (cand := cand) (z := z2) hrep2 ℓ1 hℓ1)).Nonempty := by
    have hscale1 :=
      gInt_natScale (f := f) (cand := cand) (k := k) (z := z1) (rep := hrep1)
        (n := ℓ2) (hn := hℓ2) (hanon := hanon) (hcons := hcons) (hbc := hbc) (hwf := hwf)
    have hscale2 :=
      gInt_natScale (f := f) (cand := cand) (k := k) (z := z2) (rep := hrep2)
        (n := ℓ1) (hn := hℓ1) (hanon := hanon) (hcons := hcons) (hbc := hbc) (hwf := hwf)
    simpa [gRat, hscale1, hscale2] using hinter
  have hscale1 :=
    gInt_natScale (f := f) (cand := cand) (k := k) (z := z1) (rep := hrep1)
      (n := ℓ2) (hn := hℓ2) (hanon := hanon) (hcons := hcons) (hbc := hbc) (hwf := hwf)
  have hscale2 :=
    gInt_natScale (f := f) (cand := cand) (k := k) (z := z2) (rep := hrep2)
      (n := ℓ1) (hn := hℓ1) (hanon := hanon) (hcons := hcons) (hbc := hbc) (hwf := hwf)
  have hcons' :=
    gInt_consistent (f := f) (cand := cand) (hanon := hanon) (hcons := hcons) (hbc := hbc)
      (rep1 := IntRep.scale (cand := cand) (z := z1) hrep1 ℓ2 hℓ2)
      (rep2 := IntRep.scale (cand := cand) (z := z2) hrep2 ℓ1 hℓ1) hinter'
  have hcons'' :
      gInt f cand (scaleVectorZ (C := C) ℓ2 z1 + scaleVectorZ (C := C) ℓ1 z2)
          (IntRep.add cand
            (IntRep.scale (cand := cand) (z := z1) hrep1 ℓ2 hℓ2)
            (IntRep.scale (cand := cand) (z := z2) hrep2 ℓ1 hℓ1)) =
        gInt f cand z1 hrep1 ∩ gInt f cand z2 hrep2 := by
    simpa [hscale1, hscale2] using hcons'
  have hsum :
      gRat f cand (q1 + q2) repSum' =
        gRat f cand q1 ⟨z1, ℓ1, hℓ1, hrep1, hq1⟩ ∩
          gRat f cand q2 ⟨z2, ℓ2, hℓ2, hrep2, hq2⟩ := by
    simpa [gRat, RatRep.add] using hcons''
  simpa [hrepSum] using hsum

noncomputable def gHat (f : Rule ℕ C) (cand : Finset C) (q : Vector C)
    (hzero : IsBallotVector cand q) (hne : (ballotSpaceC cand).Nonempty) : Finset (Finset C) :=
  gRat f cand q (Classical.choice (RatRep.exists_of_support (cand := cand) (q := q)
    (hzero := hzero) (hne := hne)))

lemma gHat_nonempty (f : Rule ℕ C) (cand : Finset C) (q : Vector C)
    (hzero : IsBallotVector cand q) (hne : (ballotSpaceC cand).Nonempty)
    (k : ℕ) (hwf : Rule.WellFormed f k) :
    (gHat f cand q hzero hne).Nonempty := by
  classical
  let rep := Classical.choice (RatRep.exists_of_support (cand := cand) (q := q)
    (hzero := hzero) (hne := hne))
  have hnonempty := gRat_nonempty (f := f) (cand := cand) (q := q) (rep := rep) (k := k) hwf
  simpa [gHat, rep] using hnonempty

lemma gHat_committee (f : Rule ℕ C) (cand : Finset C) (q : Vector C)
    (hzero : IsBallotVector cand q) (hne : (ballotSpaceC cand).Nonempty)
    (k : ℕ) (hwf : Rule.WellFormed f k) {W : Finset C}
    (hW : W ∈ gHat f cand q hzero hne) :
    W ⊆ cand ∧ W.card = k := by
  classical
  let rep := Classical.choice (RatRep.exists_of_support (cand := cand) (q := q)
    (hzero := hzero) (hne := hne))
  have hW' : W ∈ gRat f cand q rep := by
    simpa [gHat, rep] using hW
  exact gRat_committee (f := f) (cand := cand) (q := q) (rep := rep) (k := k) hwf hW'

lemma gHat_eq_of_rep_full (f : Rule ℕ C) (cand : Finset C) (k : ℕ) (q : Vector C)
    (hzero : IsBallotVector cand q) (hne : (ballotSpaceC cand).Nonempty) (rep : RatRep cand q)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gHat f cand q hzero hne = gRat f cand q rep := by
  classical
  let rep' := Classical.choice (RatRep.exists_of_support (cand := cand) (q := q)
    (hzero := hzero) (hne := hne))
  have hEq :=
    gRat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := q)
      (rep1 := rep') (rep2 := rep) (hne := hne) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  simpa [gHat, rep'] using hEq

lemma gHat_natScale (f : Rule ℕ C) (cand : Finset C) (k : ℕ) (q : Vector C)
    (hzero : IsBallotVector cand q) (hne : (ballotSpaceC cand).Nonempty)
    (n : ℕ) (hn : 0 < n) (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gHat f cand (scaleVectorQ n q) (by
        intro A hA
        simp [scaleVectorQ, hzero A hA]) hne =
      gHat f cand q hzero hne := by
  classical
  let rep := Classical.choice (RatRep.exists_of_support (cand := cand) (q := q)
    (hzero := hzero) (hne := hne))
  have hEq :=
    gRat_natScale (f := f) (cand := cand) (k := k) (q := q) (rep := rep)
      (n := n) (hn := hn) (hanon := hanon) (hcons := hcons) (hbc := hbc) (hwf := hwf)
  have hEq1 :=
    gHat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := scaleVectorQ n q)
      (hzero := by
        intro A hA
        simp [scaleVectorQ, hzero A hA]) (hne := hne)
      (rep := RatRep.scale cand rep n hn) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hEq2 :=
    gHat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := q)
      (hzero := hzero) (hne := hne) (rep := rep) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  simpa [hEq1, hEq2] using hEq

lemma gHat_consistent (f : Rule ℕ C) (cand : Finset C) (k : ℕ)
    (q1 q2 : Vector C)
    (hzero1 : IsBallotVector cand q1) (hzero2 : IsBallotVector cand q2)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hinter :
      (gHat f cand q1 hzero1 hne ∩ gHat f cand q2 hzero2 hne).Nonempty) :
    gHat f cand (q1 + q2)
        (by
          intro A hA
          simp [hzero1 A hA, hzero2 A hA]) hne =
      gHat f cand q1 hzero1 hne ∩ gHat f cand q2 hzero2 hne := by
  classical
  let rep1 := Classical.choice (RatRep.exists_of_support (cand := cand) (q := q1)
    (hzero := hzero1) (hne := hne))
  let rep2 := Classical.choice (RatRep.exists_of_support (cand := cand) (q := q2)
    (hzero := hzero2) (hne := hne))
  let repSum := Classical.choice (RatRep.exists_of_support (cand := cand) (q := q1 + q2)
    (hzero := by
      intro A hA
      simp [hzero1 A hA, hzero2 A hA]) (hne := hne))
  have hEq1 :=
    gHat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := q1)
      (hzero := hzero1) (hne := hne) (rep := rep1) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hEq2 :=
    gHat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := q2)
      (hzero := hzero2) (hne := hne) (rep := rep2) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hEqSum :=
    gHat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := q1 + q2)
      (hzero := by
        intro A hA
        simp [hzero1 A hA, hzero2 A hA]) (hne := hne) (rep := repSum)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hinter' :
      (gRat f cand q1 rep1 ∩ gRat f cand q2 rep2).Nonempty := by
    simpa [hEq1, hEq2] using hinter
  have hcons' :=
    gRat_consistent (f := f) (cand := cand) (k := k) (q1 := q1) (q2 := q2)
      (rep1 := rep1) (rep2 := rep2) (repSum := repSum) (hne := hne) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) hinter'
  simpa [hEq1, hEq2, hEqSum] using hcons'

lemma gHat_eq_of_hne (f : Rule ℕ C) (cand : Finset C) (k : ℕ) (q : Vector C)
    (hzero : IsBallotVector cand q) (hne1 hne2 : (ballotSpaceC cand).Nonempty)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gHat f cand q hzero hne1 = gHat f cand q hzero hne2 := by
  classical
  let rep := Classical.choice (RatRep.exists_of_support (cand := cand) (q := q)
    (hzero := hzero) (hne := hne1))
  have hEq1 :=
    gHat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := q)
      (hzero := hzero) (hne := hne1) (rep := rep) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hEq2 :=
    gHat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := q)
      (hzero := hzero) (hne := hne2) (rep := rep) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  calc
    gHat f cand q hzero hne1 = gRat f cand q rep := hEq1
    _ = gHat f cand q hzero hne2 := by simpa using hEq2.symm

lemma gHat_neutral (f : Rule ℕ C) (cand : Finset C) (k : ℕ) (q : Vector C)
    (hzero : IsBallotVector cand q) (hne : (ballotSpaceC cand).Nonempty) (τ : Equiv.Perm C)
    (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    gHat f (cand.image τ) (permuteVector τ q)
        (IsBallotVector.permute (cand := cand) (τ := τ) (q := q) hzero)
        (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) =
      permuteCommittees τ (gHat f cand q hzero hne) := by
  classical
  have hbcτ : Rule.BallotCountInvariant f (cand.image τ) :=
    Rule.BallotCountInvariant.image (f := f) (cand := cand) (τ := τ) hbc hneu
  let rep := Classical.choice (RatRep.exists_of_support (cand := cand) (q := q)
    (hzero := hzero) (hne := hne))
  let rep' := RatRep.permute (cand := cand) (τ := τ) rep
  have hEq1 :=
    gHat_eq_of_rep_full (f := f) (cand := cand.image τ) (k := k)
      (q := permuteVector τ q)
      (hzero := IsBallotVector.permute (cand := cand) (τ := τ) (q := q) hzero)
      (hne := ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne)
      (rep := rep') (hanon := hanon) (hcons := hcons) (hneu := hneu)
      (hbc := hbcτ) (hwf := hwf)
  have hEq2 :=
    gHat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := q)
      (hzero := hzero) (hne := hne) (rep := rep) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hRat :=
    gRat_neutral (f := f) (cand := cand) (q := q) (rep := rep) (τ := τ)
      (hbc := hbc) (hneu := hneu)
  simpa [hEq1, hEq2] using hRat

lemma ballotSpaceC_nonempty_of_profile (P : Profile ℕ C) :
    (ballotSpaceC P.candidates).Nonempty := by
  rcases P.voters_nonempty with ⟨v, hv⟩
  refine ⟨P.approves v, ?_⟩
  exact mem_ballotSpaceC_iff.mpr ⟨P.approves_subset v hv, P.approves_nonempty v hv⟩

lemma profileVectorRat_ballotSpace_zero (P : Profile ℕ C) :
    IsBallotVector P.candidates (profileVectorRat P) := by
  intro A hA
  have hnot : ¬ P.IsBallot A := by
    intro hBallot
    exact hA (mem_ballotSpaceC_iff.mpr hBallot)
  have hcount : countBallot P A = 0 :=
    countBallot_eq_zero_of_not_ballot (P := P) (A := A) hnot
  simp [profileVectorRat, hcount]

lemma profileVectorRat_ballotSpace_zero_of_candidates (P : Profile ℕ C) (cand : Finset C)
    (hcand : P.candidates = cand) :
    IsBallotVector cand (profileVectorRat P) := by
  simpa [hcand] using profileVectorRat_ballotSpace_zero P

lemma gHat_profileVectorRat (f : Rule ℕ C) (k : ℕ) (P : Profile ℕ C)
    (hbc : Rule.BallotCountInvariant f P.candidates) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f) (hwf : Rule.WellFormed f k) :
    gHat f P.candidates (profileVectorRat P) (profileVectorRat_ballotSpace_zero P)
        (ballotSpaceC_nonempty_of_profile P) = f P := by
  classical
  let cand := P.candidates
  let v : Finset C → ℕ := fun A => countBallot P A
  have hvzero : IsBallotVector cand v := by
    intro A hA
    have hnot : ¬ P.IsBallot A := by
      intro hBallot
      exact hA (mem_ballotSpaceC_iff.mpr hBallot)
    exact countBallot_eq_zero_of_not_ballot (P := P) (A := A) hnot
  have hvpos : ∃ A ∈ ballotSpaceC cand, 0 < v A := by
    rcases P.voters_nonempty with ⟨voter, hvoter⟩
    refine ⟨P.approves voter, ?_, ?_⟩
    · exact mem_ballotSpaceC_iff.mpr
        ⟨P.approves_subset voter hvoter, P.approves_nonempty voter hvoter⟩
    · have hmem : voter ∈ (P.voters.filter fun v => P.approves v = P.approves voter) := by
        simp [hvoter]
      have hcardpos :
          0 < (P.voters.filter fun v => P.approves v = P.approves voter).card := by
        exact Finset.card_pos.mpr ⟨voter, hmem⟩
      simpa [v, countBallot] using hcardpos
  let hrep : RatRep cand (profileVectorRat P) := by
    refine ⟨fun A => (v A : ℤ), 1, by decide, ?_, ?_⟩
    · refine ⟨v, 0, ?_, ?_, ?_⟩
      · intro A hA
        simpa [v] using hvzero A hA
      · simpa [v] using hvpos
      · funext A
        simp [v, ballotVectorOneZ, ballotVectorOne]
    · funext A
      simp [v, profileVectorRat]
  have hzero := profileVectorRat_ballotSpace_zero P
  have hne := ballotSpaceC_nonempty_of_profile P
  have hEq :=
    gHat_eq_of_rep_full (f := f) (cand := cand) (k := k) (q := profileVectorRat P)
      (hzero := hzero) (hne := hne) (rep := hrep)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
  have hvec :
      profileVectorRat (profileOfNatVector cand hrep.hrep.v hrep.hrep.hzero hrep.hrep.hpos) =
        profileVectorRat P := by
    funext A
    dsimp [hrep]
    have hA :=
      congrArg (fun f => f A)
        (profileOfNatVector_vector (cand := cand) (v := v)
          (hzero := hvzero) (hpos := hvpos))
    simpa [profileVectorRat, v] using hA
  have hPcand : P.candidates = cand := rfl
  have hP'cand :
      (profileOfNatVector cand hrep.hrep.v hrep.hrep.hzero hrep.hrep.hpos).candidates =
        cand := by
    simpa using
      profileOfNatVector_candidates (cand := cand) (v := hrep.hrep.v)
        (hzero := hrep.hrep.hzero) (hpos := hrep.hrep.hpos)
  have hbc' := hbc _ _ hPcand hP'cand hvec.symm
  have hrepEq : gRat f cand (profileVectorRat P) hrep = f P := by
    simpa [gRat, gInt, gNat] using hbc'.symm
  exact hEq.trans hrepEq

lemma domain_extension (f : Rule ℕ C) (cand : Finset C) (k : ℕ)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    (∀ q1 q2 (hzero1 : IsBallotVector cand q1) (hzero2 : IsBallotVector cand q2),
        (gHat f cand q1 hzero1 hne ∩ gHat f cand q2 hzero2 hne).Nonempty →
          gHat f cand (q1 + q2)
              (by
                intro A hA
                simp [hzero1 A hA, hzero2 A hA]) hne =
            gHat f cand q1 hzero1 hne ∩ gHat f cand q2 hzero2 hne) ∧
    (∀ q (hzero : IsBallotVector cand q) (τ : Equiv.Perm C),
        gHat f (cand.image τ) (permuteVector τ q)
            (IsBallotVector.permute (cand := cand) (τ := τ) (q := q) hzero)
            (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) =
          permuteCommittees τ (gHat f cand q hzero hne)) ∧
    (∀ P : Profile ℕ C, ∀ hPcand : P.candidates = cand,
        gHat f cand (profileVectorRat P)
            (profileVectorRat_ballotSpace_zero_of_candidates P cand hPcand) hne = f P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q1 q2 hzero1 hzero2 hinter
    exact gHat_consistent (f := f) (cand := cand) (k := k) (q1 := q1) (q2 := q2)
      (hzero1 := hzero1) (hzero2 := hzero2) (hne := hne) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) hinter
  · intro q hzero τ
    exact gHat_neutral (f := f) (cand := cand) (k := k) (q := q)
      (hzero := hzero) (hne := hne) (τ := τ) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf)
  · intro P hPcand
    have hzero : IsBallotVector cand (profileVectorRat P) :=
      profileVectorRat_ballotSpace_zero_of_candidates P cand hPcand
    have hneP : (ballotSpaceC cand).Nonempty := by
      simpa [hPcand] using ballotSpaceC_nonempty_of_profile P
    have hbcP : Rule.BallotCountInvariant f P.candidates := by
      simpa [hPcand] using hbc
    have hEqP :=
      gHat_profileVectorRat (f := f) (k := k) (P := P) (hbc := hbcP) (hanon := hanon)
        (hcons := hcons) (hneu := hneu) (hwf := hwf)
    have hEqP' :
        gHat f cand (profileVectorRat P)
            (by
              simpa [hPcand] using profileVectorRat_ballotSpace_zero P) hneP = f P := by
      simpa [hPcand] using hEqP
    have hEqHne :=
      gHat_eq_of_hne (f := f) (cand := cand) (k := k) (q := profileVectorRat P)
        (hzero := hzero) (hne1 := hneP) (hne2 := hne)
        (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
    calc
      gHat f cand (profileVectorRat P) hzero hne
          = gHat f cand (profileVectorRat P) hzero hneP := by
              simpa using hEqHne.symm
      _ = f P := hEqP'

lemma domain (f : Rule ℕ C) (cand : Finset C) (k : ℕ)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k) :
    (∀ q (hzero : IsBallotVector cand q), (gHat f cand q hzero hne).Nonempty) ∧
    (∀ q1 q2 (hzero1 : IsBallotVector cand q1) (hzero2 : IsBallotVector cand q2),
        (gHat f cand q1 hzero1 hne ∩ gHat f cand q2 hzero2 hne).Nonempty →
          gHat f cand (q1 + q2)
              (by
                intro A hA
                simp [hzero1 A hA, hzero2 A hA]) hne =
            gHat f cand q1 hzero1 hne ∩ gHat f cand q2 hzero2 hne) ∧
    (∀ q (hzero : IsBallotVector cand q) (τ : Equiv.Perm C),
        gHat f (cand.image τ) (permuteVector τ q)
            (IsBallotVector.permute (cand := cand) (τ := τ) (q := q) hzero)
            (ballotSpaceC_nonempty_image (cand := cand) (τ := τ) hne) =
          permuteCommittees τ (gHat f cand q hzero hne)) ∧
    (∀ P : Profile ℕ C, ∀ hPcand : P.candidates = cand,
        gHat f cand (profileVectorRat P)
            (profileVectorRat_ballotSpace_zero_of_candidates P cand hPcand) hne = f P) := by
  have hdom :=
    domain_extension (f := f) (cand := cand) (k := k) (hne := hne) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
  refine ⟨?_, hdom.1, hdom.2.1, hdom.2.2⟩
  intro q hzero
  exact gHat_nonempty (f := f) (cand := cand) (q := q) (hzero := hzero) (hne := hne)
    (k := k) hwf

end DongLederer
