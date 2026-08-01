import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Rat.Defs

import ABCVoting.Characterizations.DongLederer.Profiles

open Finset

namespace DongLederer

open Profile

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- All possible nonempty ballots over the candidate set. -/
def ballotSpace (P : Profile V C) : Finset (Finset C) :=
  P.candidates.powerset.erase ∅

/-- The number of voters who submit exactly ballot `A`. -/
def countBallot (P : Profile V C) (A : Finset C) : ℕ :=
  ((Finset.univ : Finset V).filter fun v => P.approves v = A).card

/-- Vector form of a profile: counts for each ballot. -/
def profileVector (P : Profile V C) : Finset C → ℕ :=
  fun A => countBallot P A

/-- Rational-valued profile vector. -/
def profileVectorRat (P : Profile V C) : Finset C → ℚ :=
  fun A => (countBallot P A : ℚ)

/--
Duplicate each voter `n` times. The new voter type is `V × Fin n`,
so every original ballot appears `n` times.
-/
def duplicateProfile (P : Profile V C) (n : ℕ) :
    Profile (V × Fin n) C where
  candidates := P.candidates
  approves := fun vi => P.approves vi.1
  approves_subset := by
    intro vi
    exact P.approves_subset vi.1
  approves_nonempty := by
    intro vi
    exact P.approves_nonempty vi.1

lemma countBallot_duplicate (P : Profile V C) (n : ℕ) (A : Finset C) :
    countBallot (duplicateProfile P n) A =
      countBallot P A * n := by
  classical
  unfold countBallot duplicateProfile
  have hfilter :
      ((Finset.univ : Finset (V × Fin n)).filter
          fun x : V × Fin n => P.approves x.1 = A) =
        ((Finset.univ : Finset V).filter fun v => P.approves v = A) ×ˢ
          (Finset.univ : Finset (Fin n)) := by
    simpa using
      (Finset.filter_product_left (s := (Finset.univ : Finset V))
        (t := (Finset.univ : Finset (Fin n))) (p := fun v => P.approves v = A))
  calc
    (((Finset.univ : Finset (V × Fin n)).filter
        fun x : V × Fin n => P.approves x.1 = A)).card
        = ((((Finset.univ : Finset V).filter fun v => P.approves v = A) ×ˢ
            (Finset.univ : Finset (Fin n)))).card := by
            simpa [hfilter]
    _ = (((Finset.univ : Finset V).filter fun v => P.approves v = A).card) *
          ((Finset.univ : Finset (Fin n)).card) := by
          simpa using
            (Finset.card_product
              ((Finset.univ : Finset V).filter fun v => P.approves v = A)
              (Finset.univ : Finset (Fin n)))
    _ = (((Finset.univ : Finset V).filter fun v => P.approves v = A).card) * n := by
          simp

lemma profileVectorRat_duplicate (P : Profile V C) (n : ℕ) :
    profileVectorRat (duplicateProfile P n) =
      fun A => (n : ℚ) * profileVectorRat P A := by
  funext A
  simp [profileVectorRat, countBallot_duplicate, mul_comm]

lemma countBallot_sumProfiles {V' : Type*} [Fintype V'] [DecidableEq V']
    (P : Profile V C) (Q : Profile V' C) (hcand : P.candidates = Q.candidates)
    (A : Finset C) :
    countBallot (Profile.sumProfiles P Q hcand) A =
      countBallot P A + countBallot Q A := by
  classical
  unfold countBallot Profile.sumProfiles
  set S : Finset (Sum V V') := (Finset.univ : Finset V).image Sum.inl
  set T : Finset (Sum V V') := (Finset.univ : Finset V').image Sum.inr
  have huniv : (Finset.univ : Finset (Sum V V')) = S ∪ T := by
    ext v
    cases v <;> simp [S, T]
  have hfilter :
      ((Finset.univ : Finset (Sum V V')).filter
          (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) =
        (S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) ∪
          (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) := by
    calc
      ((Finset.univ : Finset (Sum V V')).filter
          (fun v => (Profile.sumProfiles P Q hcand).approves v = A))
          = ((S ∪ T).filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) := by
            simpa [huniv]
      _ = (S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) ∪
            (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) := by
            simpa using
              (Finset.filter_union
                (s₁ := S) (s₂ := T)
                (p := fun v => (Profile.sumProfiles P Q hcand).approves v = A))
  have hdisj :
      Disjoint (S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A))
        (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvS hvT
    have hvS' : v ∈ S := (Finset.mem_filter.mp hvS).1
    have hvT' : v ∈ T := (Finset.mem_filter.mp hvT).1
    rcases Finset.mem_image.mp hvS' with ⟨v0, _, rfl⟩
    rcases Finset.mem_image.mp hvT' with ⟨v1, _, hEq⟩
    cases hEq
  have hleft :
      (S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card =
        countBallot P A := by
    have hfilterLeft :
        (S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) =
          ((Finset.univ : Finset V).filter fun v => P.approves v = A).image Sum.inl := by
      simpa [S, Profile.sumProfiles] using
        (Finset.filter_image (s := (Finset.univ : Finset V)) (f := Sum.inl)
          (p := fun v => (Profile.sumProfiles P Q hcand).approves v = A))
    calc
      (S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card
          = (((Finset.univ : Finset V).filter fun v => P.approves v = A).image Sum.inl).card := by
              rw [hfilterLeft]
      _ = ((Finset.univ : Finset V).filter fun v => P.approves v = A).card := by
            exact Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)
  have hright :
      (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card =
        countBallot Q A := by
    have hfilterRight :
        (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) =
          ((Finset.univ : Finset V').filter fun v => Q.approves v = A).image Sum.inr := by
      simpa [T, Profile.sumProfiles] using
        (Finset.filter_image (s := (Finset.univ : Finset V')) (f := Sum.inr)
          (p := fun v => (Profile.sumProfiles P Q hcand).approves v = A))
    calc
      (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card
          = (((Finset.univ : Finset V').filter fun v => Q.approves v = A).image Sum.inr).card := by
              rw [hfilterRight]
      _ = ((Finset.univ : Finset V').filter fun v => Q.approves v = A).card := by
            exact Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)
  calc
    (((Finset.univ : Finset (Sum V V')).filter
        (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card)
        = ((S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) ∪
            (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A))).card := by
              simpa [hfilter]
    _ = (S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card +
          (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card := by
          exact Finset.card_union_of_disjoint hdisj
    _ = countBallot P A + countBallot Q A := by
          simpa [hleft, hright]

lemma profileVectorRat_sumProfiles {V' : Type*} [Fintype V'] [DecidableEq V']
    (P : Profile V C) (Q : Profile V' C) (hcand : P.candidates = Q.candidates) :
    profileVectorRat (Profile.sumProfiles P Q hcand) =
      fun A => profileVectorRat P A + profileVectorRat Q A := by
  funext A
  simp [profileVectorRat, countBallot_sumProfiles]

lemma countBallot_permuteVoters (π : Equiv.Perm V) (P : Profile V C) (A : Finset C) :
    countBallot (Profile.permuteVoters π P) A = countBallot P A := by
  classical
  unfold countBallot Profile.permuteVoters
  have hfilter :
      ((Finset.univ : Finset V).filter (fun v => P.approves (π.symm v) = A)) =
        (((Finset.univ : Finset V).filter fun v => P.approves v = A).image π) := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_filter.mp hv with ⟨_, hEq⟩
      refine Finset.mem_image.mpr ?_
      refine ⟨π.symm v, ?_, by simp⟩
      refine Finset.mem_filter.mpr ?_
      constructor
      · simp
      · simpa using hEq
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨v0, hv0f, rfl⟩
      rcases Finset.mem_filter.mp hv0f with ⟨_, hEq⟩
      refine Finset.mem_filter.mpr ?_
      constructor
      · simp
      · simpa using hEq
  calc
    (((Finset.univ : Finset V).filter (fun v => P.approves (π.symm v) = A)).card)
        = ((((Finset.univ : Finset V).filter fun v => P.approves v = A).image π).card) := by
          simpa [hfilter]
    _ = (((Finset.univ : Finset V).filter fun v => P.approves v = A).card) := by
          exact Finset.card_image_of_injective _ π.injective

lemma countBallot_relabelVoters {V' : Type*} [Fintype V'] [DecidableEq V']
    (e : V ≃ V') (P : Profile V C) (A : Finset C) :
    countBallot (Profile.relabelVoters e P) A = countBallot P A := by
  classical
  unfold countBallot Profile.relabelVoters
  have hfilter :
      ((Finset.univ : Finset V').filter (fun v => P.approves (e.symm v) = A)) =
        (((Finset.univ : Finset V).filter fun v => P.approves v = A).image e) := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_filter.mp hv with ⟨_, hEq⟩
      refine Finset.mem_image.mpr ?_
      refine ⟨e.symm v, ?_, by simp⟩
      refine Finset.mem_filter.mpr ?_
      constructor
      · simp
      · simpa using hEq
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨v0, hv0f, rfl⟩
      rcases Finset.mem_filter.mp hv0f with ⟨_, hEq⟩
      refine Finset.mem_filter.mpr ?_
      constructor
      · simp
      · simpa using hEq
  calc
    (((Finset.univ : Finset V').filter (fun v => P.approves (e.symm v) = A)).card)
        = ((((Finset.univ : Finset V).filter fun v => P.approves v = A).image e).card) := by
          simpa [hfilter]
    _ = (((Finset.univ : Finset V).filter fun v => P.approves v = A).card) := by
          exact Finset.card_image_of_injective _ e.injective

lemma countBallot_permuteCandidates (τ : Equiv.Perm C) (P : Profile V C) (A : Finset C) :
    countBallot (Profile.permuteCandidates τ P) (A.image τ) = countBallot P A := by
  classical
  unfold countBallot Profile.permuteCandidates
  have himg : ∀ v, (P.approves v).image τ = A.image τ ↔ P.approves v = A := by
    intro v
    exact (Finset.image_injective τ.injective).eq_iff
  simp [himg]

lemma profileVectorRat_permuteVoters (π : Equiv.Perm V) (P : Profile V C) :
    profileVectorRat (Profile.permuteVoters π P) = profileVectorRat P := by
  funext A
  simp [profileVectorRat, countBallot_permuteVoters]

lemma profileVectorRat_relabelVoters {V' : Type*} [Fintype V'] [DecidableEq V']
    (e : V ≃ V') (P : Profile V C) :
    profileVectorRat (Profile.relabelVoters e P) = profileVectorRat P := by
  funext A
  simp [profileVectorRat, countBallot_relabelVoters]

lemma profileVectorRat_permuteCandidates (τ : Equiv.Perm C) (P : Profile V C) :
    profileVectorRat (Profile.permuteCandidates τ P) =
      fun A => profileVectorRat P (A.image τ.symm) := by
  classical
  funext A
  have himage : (A.image τ.symm).image τ = A := by
    ext c
    constructor
    · intro hc
      rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      simpa using hy
    · intro hc
      refine Finset.mem_image.mpr ?_
      refine ⟨τ.symm c, ?_, by simp⟩
      exact Finset.mem_image.mpr ⟨c, hc, by simp⟩
  have h := countBallot_permuteCandidates (τ := τ) (P := P) (A := A.image τ.symm)
  have h' : countBallot (Profile.permuteCandidates τ P) A = countBallot P (A.image τ.symm) := by
    simpa [himage] using h
  simp [profileVectorRat, h']

lemma approves_isBallot (P : Profile V C) (v : V) :
    P.IsBallot (P.approves v) := by
  exact ⟨P.approves_subset v, P.approves_nonempty v⟩

lemma approves_mem_ballotSpace (P : Profile V C) (v : V) :
    P.approves v ∈ ballotSpace P := by
  classical
  refine Finset.mem_erase.mpr ?_
  refine ⟨Finset.nonempty_iff_ne_empty.mp (P.approves_nonempty v), ?_⟩
  exact Finset.mem_powerset.mpr (P.approves_subset v)

lemma countBallot_eq_zero_of_not_ballot (P : Profile V C) (A : Finset C)
    (hA : ¬ P.IsBallot A) : countBallot P A = 0 := by
  classical
  unfold countBallot
  apply Finset.card_eq_zero.mpr
  apply (Finset.filter_eq_empty_iff).2
  intro v hv hEq
  have hBallot : P.IsBallot (P.approves v) := approves_isBallot (P := P) v
  exact hA (by simpa [hEq] using hBallot)

end DongLederer
