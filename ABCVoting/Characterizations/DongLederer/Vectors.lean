import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Rat.Defs

import ABCVoting.Characterizations.DongLederer.Profiles

open Finset

namespace DongLederer

open Profile

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- All possible nonempty ballots over the candidate set. -/
def ballotSpace (P : Profile V C) : Finset (Finset C) :=
  P.candidates.powerset.erase ∅

/-- The number of voters who submit exactly ballot `A`. -/
def countBallot (P : Profile V C) (A : Finset C) : ℕ :=
  (P.voters.filter fun v => P.approves v = A).card

/-- Vector form of a profile: counts for each ballot. -/
def profileVector (P : Profile V C) : Finset C → ℕ :=
  fun A => countBallot P A

/-- Rational-valued profile vector. -/
def profileVectorRat (P : Profile V C) : Finset C → ℚ :=
  fun A => (countBallot P A : ℚ)

-- ============================================================================
-- Scaling (voter duplication)
-- ============================================================================

/--
Duplicate each voter `n` times. The new voter type is `V × Fin n`,
so every original ballot appears `n` times.
-/
def duplicateProfile (P : Profile V C) (n : ℕ) (hpos : 0 < n) :
    Profile (V × Fin n) C where
  voters := P.voters ×ˢ (Finset.univ : Finset (Fin n))
  candidates := P.candidates
  approves := fun vi => P.approves vi.1
  approves_subset := by
    intro vi hvi
    rcases Finset.mem_product.mp hvi with ⟨hv, _⟩
    exact P.approves_subset vi.1 hv
  approves_nonempty := by
    intro vi hvi
    rcases Finset.mem_product.mp hvi with ⟨hv, _⟩
    exact P.approves_nonempty vi.1 hv
  voters_nonempty := by
    rcases P.voters_nonempty with ⟨v, hv⟩
    refine ⟨(v, ⟨0, hpos⟩), ?_⟩
    exact Finset.mem_product.mpr ⟨hv, by simp⟩

lemma countBallot_duplicate (P : Profile V C) (n : ℕ) (hpos : 0 < n) (A : Finset C) :
    countBallot (duplicateProfile P n hpos) A =
      countBallot P A * n := by
  classical
  unfold countBallot duplicateProfile
  have hfilter :
      ((P.voters ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun x : V × Fin n => P.approves x.1 = A) =
        (P.voters.filter fun v => P.approves v = A) ×ˢ
          (Finset.univ : Finset (Fin n)) := by
    simpa using
      (Finset.filter_product_left (s := P.voters) (t := (Finset.univ : Finset (Fin n)))
        (p := fun v => P.approves v = A))
  calc
    ((P.voters ×ˢ (Finset.univ : Finset (Fin n))).filter
        fun x : V × Fin n => P.approves x.1 = A).card
        = ((P.voters.filter fun v => P.approves v = A) ×ˢ
            (Finset.univ : Finset (Fin n))).card := by
            simpa [hfilter]
    _ = (P.voters.filter fun v => P.approves v = A).card *
          (Finset.univ : Finset (Fin n)).card := by
          simpa using
            (Finset.card_product (P.voters.filter fun v => P.approves v = A)
              (Finset.univ : Finset (Fin n)))
    _ = (P.voters.filter fun v => P.approves v = A).card * n := by
          simp

lemma profileVector_duplicate (P : Profile V C) (n : ℕ) (hpos : 0 < n) :
    profileVector (duplicateProfile P n hpos) =
      fun A => n * profileVector P A := by
  funext A
  simp [profileVector, countBallot_duplicate, Nat.mul_comm]

lemma profileVectorRat_duplicate (P : Profile V C) (n : ℕ) (hpos : 0 < n) :
    profileVectorRat (duplicateProfile P n hpos) =
      fun A => (n : ℚ) * profileVectorRat P A := by
  funext A
  simp [profileVectorRat, countBallot_duplicate, mul_comm]

-- ============================================================================
-- Disjoint sum over different voter types
-- ============================================================================

lemma countBallot_sumProfiles {V' : Type*} [DecidableEq V']
    (P : Profile V C) (Q : Profile V' C) (hcand : P.candidates = Q.candidates)
    (A : Finset C) :
    countBallot (Profile.sumProfiles P Q hcand) A =
      countBallot P A + countBallot Q A := by
  classical
  unfold countBallot Profile.sumProfiles
  set S : Finset (Sum V V') := P.voters.image Sum.inl
  set T : Finset (Sum V V') := Q.voters.image Sum.inr
  have hfilter :
      (S ∪ T).filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A) =
        S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A) ∪
          T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A) := by
    simpa [S, T] using
      (Finset.filter_union (s₁ := S) (s₂ := T)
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
          (P.voters.filter fun v => P.approves v = A).image Sum.inl := by
      simpa [S] using
        (Finset.filter_image (s := P.voters) (f := Sum.inl)
          (p := fun v => (Profile.sumProfiles P Q hcand).approves v = A))
    calc
      (S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card
          = ((P.voters.filter fun v => P.approves v = A).image Sum.inl).card := by
              rw [hfilterLeft]
      _ = (P.voters.filter fun v => P.approves v = A).card := by
            exact Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)
  have hright :
      (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card =
        countBallot Q A := by
    have hfilterRight :
        (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) =
          (Q.voters.filter fun v => Q.approves v = A).image Sum.inr := by
      simpa [T] using
        (Finset.filter_image (s := Q.voters) (f := Sum.inr)
          (p := fun v => (Profile.sumProfiles P Q hcand).approves v = A))
    calc
      (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card
          = ((Q.voters.filter fun v => Q.approves v = A).image Sum.inr).card := by
              rw [hfilterRight]
      _ = (Q.voters.filter fun v => Q.approves v = A).card := by
            exact Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)
  calc
    ((S ∪ T).filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card
        = ((S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)) ∪
            (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A))).card := by
              simpa [hfilter]
    _ = (S.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card +
          (T.filter (fun v => (Profile.sumProfiles P Q hcand).approves v = A)).card := by
          exact Finset.card_union_of_disjoint hdisj
    _ = countBallot P A + countBallot Q A := by
          simpa [hleft, hright]

lemma profileVector_sumProfiles {V' : Type*} [DecidableEq V']
    (P : Profile V C) (Q : Profile V' C) (hcand : P.candidates = Q.candidates) :
    profileVector (Profile.sumProfiles P Q hcand) =
      fun A => profileVector P A + profileVector Q A := by
  funext A
  simp [profileVector, countBallot_sumProfiles]

lemma profileVectorRat_sumProfiles {V' : Type*} [DecidableEq V']
    (P : Profile V C) (Q : Profile V' C) (hcand : P.candidates = Q.candidates) :
    profileVectorRat (Profile.sumProfiles P Q hcand) =
      fun A => profileVectorRat P A + profileVectorRat Q A := by
  funext A
  simp [profileVectorRat, countBallot_sumProfiles]

lemma profileVectorRat_scaled_sum {V' : Type*} [DecidableEq V']
    (P : Profile V C) (Q : Profile V' C) (hcand : P.candidates = Q.candidates)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    profileVectorRat
        (Profile.sumProfiles (duplicateProfile P n hn) (duplicateProfile Q m hm) hcand) =
      fun A => (n : ℚ) * profileVectorRat P A + (m : ℚ) * profileVectorRat Q A := by
  have hsum := profileVectorRat_sumProfiles
      (P := duplicateProfile P n hn) (Q := duplicateProfile Q m hm) (hcand := hcand)
  funext A
  have hdupP := profileVectorRat_duplicate (P := P) (n := n) (hpos := hn)
  have hdupQ := profileVectorRat_duplicate (P := Q) (n := m) (hpos := hm)
  simp [hsum, hdupP, hdupQ]

lemma approves_isBallot (P : Profile V C) {v : V} (hv : v ∈ P.voters) :
    P.IsBallot (P.approves v) := by
  exact ⟨P.approves_subset v hv, P.approves_nonempty v hv⟩

lemma approves_mem_ballotSpace (P : Profile V C) {v : V} (hv : v ∈ P.voters) :
    P.approves v ∈ ballotSpace P := by
  classical
  refine Finset.mem_erase.mpr ?_
  refine ⟨Finset.nonempty_iff_ne_empty.mp (P.approves_nonempty v hv), ?_⟩
  exact Finset.mem_powerset.mpr (P.approves_subset v hv)

lemma countBallot_eq_zero_of_not_ballot (P : Profile V C) (A : Finset C)
    (hA : ¬ P.IsBallot A) : countBallot P A = 0 := by
  classical
  unfold countBallot
  apply Finset.card_eq_zero.mpr
  apply (Finset.filter_eq_empty_iff).2
  intro v hv hEq
  have hBallot : P.IsBallot (P.approves v) := approves_isBallot (P := P) hv
  exact hA (by simpa [hEq] using hBallot)

lemma countBallot_add (P Q : Profile V C) (hcand : P.candidates = Q.candidates)
    (hdis : Profile.Disjoint P Q) (A : Finset C) :
    countBallot (Profile.add P Q hcand hdis) A =
      countBallot P A + countBallot Q A := by
  classical
  unfold countBallot
  have hfilter :
      (P.voters ∪ Q.voters).filter
          (fun v => (Profile.add P Q hcand hdis).approves v = A) =
        (P.voters.filter fun v => P.approves v = A) ∪
          (Q.voters.filter fun v => Q.approves v = A) := by
    ext v
    by_cases hP : v ∈ P.voters
    · have hQ : v ∉ Q.voters := by
        intro hQ
        exact (disjoint_left.mp hdis) hP hQ
      simp [hP, hQ]
    · by_cases hQ : v ∈ Q.voters
      · simp [hP, hQ]
      · simp [hP, hQ]
  have hdisj :
      Disjoint (P.voters.filter fun v => P.approves v = A)
        (Q.voters.filter fun v => Q.approves v = A) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvP hvQ
    have hvP' : v ∈ P.voters := (Finset.mem_filter.mp hvP).1
    have hvQ' : v ∈ Q.voters := (Finset.mem_filter.mp hvQ).1
    exact (disjoint_left.mp hdis) hvP' hvQ'
  calc
    ((P.voters ∪ Q.voters).filter
        (fun v => (Profile.add P Q hcand hdis).approves v = A)).card
        = ((P.voters.filter fun v => P.approves v = A) ∪
            (Q.voters.filter fun v => Q.approves v = A)).card := by
              simpa [hfilter]
    _ = (P.voters.filter fun v => P.approves v = A).card +
          (Q.voters.filter fun v => Q.approves v = A).card := by
          exact Finset.card_union_of_disjoint hdisj

lemma countBallot_permuteVoters (π : Equiv.Perm V) (P : Profile V C) (A : Finset C) :
    countBallot (Profile.permuteVoters π P) A = countBallot P A := by
  classical
  unfold countBallot Profile.permuteVoters
  have hfilter :
      (P.voters.image π).filter (fun v => P.approves (π.symm v) = A) =
        (P.voters.filter fun v => P.approves v = A).image π := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_filter.mp hv with ⟨hvimg, hEq⟩
      rcases Finset.mem_image.mp hvimg with ⟨v0, hv0, rfl⟩
      refine Finset.mem_image.mpr ?_
      refine ⟨v0, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨hv0, by simpa using hEq⟩
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨v0, hv0f, rfl⟩
      rcases Finset.mem_filter.mp hv0f with ⟨hv0, hEq⟩
      refine Finset.mem_filter.mpr ?_
      refine ⟨Finset.mem_image_of_mem π hv0, ?_⟩
      simpa using hEq
  calc
    ((P.voters.image π).filter (fun v => P.approves (π.symm v) = A)).card
        = ((P.voters.filter fun v => P.approves v = A).image π).card := by
          simpa [hfilter]
    _ = (P.voters.filter fun v => P.approves v = A).card := by
          exact Finset.card_image_of_injective _ π.injective

lemma countBallot_relabelVoters {V' : Type*} [DecidableEq V']
    (e : V ≃ V') (P : Profile V C) (A : Finset C) :
    countBallot (Profile.relabelVoters e P) A = countBallot P A := by
  classical
  unfold countBallot Profile.relabelVoters
  have hfilter :
      (P.voters.image e).filter (fun v => P.approves (e.symm v) = A) =
        (P.voters.filter fun v => P.approves v = A).image e := by
    simpa using
      (Finset.filter_image (s := P.voters) (f := e)
        (p := fun v => P.approves (e.symm v) = A))
  calc
    ((P.voters.image e).filter (fun v => P.approves (e.symm v) = A)).card
        = ((P.voters.filter fun v => P.approves v = A).image e).card := by
          simpa [hfilter]
    _ = (P.voters.filter fun v => P.approves v = A).card := by
          exact Finset.card_image_of_injective _ e.injective

lemma countBallot_permuteCandidates (τ : Equiv.Perm C) (P : Profile V C) (A : Finset C) :
    countBallot (Profile.permuteCandidates τ P) (A.image τ) = countBallot P A := by
  classical
  unfold countBallot Profile.permuteCandidates
  have himg : ∀ v, (P.approves v).image τ = A.image τ ↔ P.approves v = A := by
    intro v
    exact (Finset.image_injective τ.injective).eq_iff
  simp [himg]

-- ============================================================================
-- Vector-level lemmas
-- ============================================================================

lemma profileVector_add (P Q : Profile V C) (hcand : P.candidates = Q.candidates)
    (hdis : Profile.Disjoint P Q) :
    profileVector (Profile.add P Q hcand hdis) =
      fun A => profileVector P A + profileVector Q A := by
  funext A
  simp [profileVector, countBallot_add]

lemma profileVector_permuteVoters (π : Equiv.Perm V) (P : Profile V C) :
    profileVector (Profile.permuteVoters π P) = profileVector P := by
  funext A
  simp [profileVector, countBallot_permuteVoters]

lemma profileVector_relabelVoters {V' : Type*} [DecidableEq V']
    (e : V ≃ V') (P : Profile V C) :
    profileVector (Profile.relabelVoters e P) = profileVector P := by
  funext A
  simp [profileVector, countBallot_relabelVoters]

lemma profileVector_permuteCandidates (τ : Equiv.Perm C) (P : Profile V C) :
    profileVector (Profile.permuteCandidates τ P) =
      fun A => profileVector P (A.image τ.symm) := by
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
  simpa [profileVector, himage] using h

lemma profileVectorRat_add (P Q : Profile V C) (hcand : P.candidates = Q.candidates)
    (hdis : Profile.Disjoint P Q) :
    profileVectorRat (Profile.add P Q hcand hdis) =
      fun A => profileVectorRat P A + profileVectorRat Q A := by
  funext A
  simp [profileVectorRat, countBallot_add]

lemma profileVectorRat_permuteVoters (π : Equiv.Perm V) (P : Profile V C) :
    profileVectorRat (Profile.permuteVoters π P) = profileVectorRat P := by
  funext A
  simp [profileVectorRat, countBallot_permuteVoters]

lemma profileVectorRat_relabelVoters {V' : Type*} [DecidableEq V']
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

end DongLederer
