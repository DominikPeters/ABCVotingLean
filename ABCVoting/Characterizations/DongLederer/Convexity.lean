import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Rat.Cast.Defs

import ABCVoting.Characterizations.DongLederer.Regions
import ABCVoting.Characterizations.DongLederer.Disjointify

namespace DongLederer

open Profile

variable {C : Type*} [DecidableEq C]

noncomputable def sumDisjointify (P Q : Profile ℕ C) (hcand : P.candidates = Q.candidates) :
    Profile ℕ C :=
  Profile.add P (disjointify P Q)
    (by simpa [disjointify] using hcand)
    (disjointify_disjoint P Q)

lemma profileVectorRat_disjointify (P Q : Profile ℕ C) :
    profileVectorRat (disjointify P Q) = profileVectorRat Q := by
  simp [disjointify, profileVectorRat_permuteVoters]

lemma profileVectorRat_sumDisjointify (P Q : Profile ℕ C) (hcand : P.candidates = Q.candidates) :
    profileVectorRat (sumDisjointify P Q hcand) =
      fun A => profileVectorRat P A + profileVectorRat Q A := by
  have hvec :=
    profileVectorRat_add (P := P) (Q := disjointify P Q)
      (hcand := by simpa [disjointify] using hcand)
      (hdis := disjointify_disjoint P Q)
  simpa [sumDisjointify, profileVectorRat_disjointify] using hvec

lemma winner_sumDisjointify (f : Rule ℕ C) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (P Q : Profile ℕ C) (hcand : P.candidates = Q.candidates)
    (W : Finset C) (hWP : W ∈ f P) (hWQ : W ∈ f Q) :
    W ∈ f (sumDisjointify P Q hcand) := by
  have hWQ' : W ∈ f (disjointify P Q) := by
    have hperm := hanon Q (disjointifyPerm P Q)
    simpa [disjointify, hperm] using hWQ
  have hnonempty : (f P ∩ f (disjointify P Q)).Nonempty := by
    exact ⟨W, Finset.mem_inter.mpr ⟨hWP, hWQ'⟩⟩
  have hcons' :=
    hcons P (disjointify P Q) (by simpa [disjointify] using hcand)
      (disjointify_disjoint P Q) hnonempty
  have hW' : W ∈ f P ∩ f (disjointify P Q) :=
    Finset.mem_inter.mpr ⟨hWP, hWQ'⟩
  simpa [sumDisjointify, hcons'] using hW'

lemma winnerRegionRat_sumDisjointify (f : Rule ℕ C) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (P Q : Profile ℕ C) (hcand : P.candidates = Q.candidates)
    (W : Finset C) (hWP : W ∈ f P) (hWQ : W ∈ f Q) :
    profileVectorRat (sumDisjointify P Q hcand) ∈ winnerRegionRat f W := by
  refine ⟨sumDisjointify P Q hcand, rfl, ?_⟩
  exact winner_sumDisjointify (f := f) hanon hcons P Q hcand W hWP hWQ

noncomputable def duplicateProfileDisjointAux (P : Profile ℕ C) :
    ℕ → {Q : Profile ℕ C // Q.candidates = P.candidates}
  | 0 => ⟨P, rfl⟩
  | n + 1 =>
      let Q := duplicateProfileDisjointAux P n
      ⟨sumDisjointify P Q.1 (by simpa [Q.2]),
        by
          simp [sumDisjointify]⟩

noncomputable def duplicateProfileDisjoint (P : Profile ℕ C) (n : ℕ) : Profile ℕ C :=
  (duplicateProfileDisjointAux P n).1

@[simp] lemma duplicateProfileDisjoint_candidates (P : Profile ℕ C) :
    ∀ n, (duplicateProfileDisjoint P n).candidates = P.candidates
  | n => (duplicateProfileDisjointAux P n).2

@[simp] lemma duplicateProfileDisjoint_succ (P : Profile ℕ C) (n : ℕ) :
    duplicateProfileDisjoint P (n + 1) =
      sumDisjointify P (duplicateProfileDisjoint P n)
        (by simpa using (duplicateProfileDisjoint_candidates (P := P) n)) := by
  rfl

lemma profileVectorRat_duplicateProfileDisjoint (P : Profile ℕ C) :
    ∀ n, profileVectorRat (duplicateProfileDisjoint P n) =
      fun A => ((n + 1 : ℕ) : ℚ) * profileVectorRat P A
  | 0 => by
      funext A
      simp [duplicateProfileDisjoint, duplicateProfileDisjointAux, profileVectorRat]
  | n + 1 => by
      funext A
      have hsum :=
        profileVectorRat_sumDisjointify (P := P) (Q := duplicateProfileDisjoint P n)
          (hcand := by
            simpa [duplicateProfileDisjoint_candidates (P := P) n])
      have hsumA :
          profileVectorRat (duplicateProfileDisjoint P (n + 1)) A =
            profileVectorRat P A + profileVectorRat (duplicateProfileDisjoint P n) A := by
        simpa using congrArg (fun f => f A) hsum
      have hind := profileVectorRat_duplicateProfileDisjoint (P := P) n
      calc
        profileVectorRat (duplicateProfileDisjoint P (n + 1)) A
            = profileVectorRat P A + profileVectorRat (duplicateProfileDisjoint P n) A := hsumA
        _ = profileVectorRat P A + ((n + 1 : ℕ) : ℚ) * profileVectorRat P A := by
            simpa using congrArg (fun f => f A) hind
        _ = profileVectorRat P A * (1 + ((n + 1 : ℕ) : ℚ)) := by
            calc
              profileVectorRat P A + ((n + 1 : ℕ) : ℚ) * profileVectorRat P A
                  = profileVectorRat P A + profileVectorRat P A * ((n + 1 : ℕ) : ℚ) := by
                      simp [mul_comm]
              _ = profileVectorRat P A * 1 + profileVectorRat P A * ((n + 1 : ℕ) : ℚ) := by
                      simpa [mul_one]
              _ = profileVectorRat P A * (1 + ((n + 1 : ℕ) : ℚ)) := by
                      simpa [mul_add] using
                        (mul_add (profileVectorRat P A) (1 : ℚ) ((n + 1 : ℕ) : ℚ)).symm
        _ = profileVectorRat P A * ((n + 2 : ℕ) : ℚ) := by
            have hnat : (1 : ℚ) + ((n + 1 : ℕ) : ℚ) = ((n + 2 : ℕ) : ℚ) := by
              calc
                (1 : ℚ) + ((n + 1 : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) + 1 := by
                  simp [add_comm]
                _ = ((n + 1 + 1 : ℕ) : ℚ) := by
                  simpa [Nat.cast_add, Nat.cast_one]
                _ = ((n + 2 : ℕ) : ℚ) := by
                  simp [Nat.add_assoc]
            rw [hnat]
        _ = ((n + 2 : ℕ) : ℚ) * profileVectorRat P A := by
            simp [mul_comm]

lemma winner_duplicateProfileDisjoint (f : Rule ℕ C) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (P : Profile ℕ C) (W : Finset C) (hW : W ∈ f P) :
    ∀ n, W ∈ f (duplicateProfileDisjoint P n)
  | 0 => hW
  | n + 1 =>
      winner_sumDisjointify (f := f) hanon hcons P (duplicateProfileDisjoint P n)
        (by simpa [duplicateProfileDisjoint_candidates (P := P) n]) W hW
        (winner_duplicateProfileDisjoint (f := f) hanon hcons P W hW n)

lemma winnerRegionRat_duplicateProfileDisjoint (f : Rule ℕ C) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (P : Profile ℕ C) (W : Finset C) (hW : W ∈ f P) :
    ∀ n, profileVectorRat (duplicateProfileDisjoint P n) ∈ winnerRegionRat f W
  | n => ⟨duplicateProfileDisjoint P n, rfl,
          winner_duplicateProfileDisjoint (f := f) hanon hcons P W hW n⟩

lemma winnerRegionRat_scaled_sum_nat (f : Rule ℕ C) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (P Q : Profile ℕ C) (hcand : P.candidates = Q.candidates)
    (W : Finset C) (hWP : W ∈ f P) (hWQ : W ∈ f Q) (n m : ℕ) :
    (fun A =>
        ((n + 1 : ℕ) : ℚ) * profileVectorRat P A +
          ((m + 1 : ℕ) : ℚ) * profileVectorRat Q A) ∈ winnerRegionRat f W := by
  have hWn : W ∈ f (duplicateProfileDisjoint P n) :=
    winner_duplicateProfileDisjoint (f := f) hanon hcons P W hWP n
  have hWm : W ∈ f (duplicateProfileDisjoint Q m) :=
    winner_duplicateProfileDisjoint (f := f) hanon hcons Q W hWQ m
  have hcand' :
      (duplicateProfileDisjoint P n).candidates = (duplicateProfileDisjoint Q m).candidates := by
    simp [duplicateProfileDisjoint_candidates, hcand]
  have hsum :=
    winnerRegionRat_sumDisjointify (f := f) hanon hcons (duplicateProfileDisjoint P n)
      (duplicateProfileDisjoint Q m) hcand' W hWn hWm
  have hvec :=
    profileVectorRat_sumDisjointify (P := duplicateProfileDisjoint P n)
      (Q := duplicateProfileDisjoint Q m) (hcand := hcand')
  have hdupP := profileVectorRat_duplicateProfileDisjoint (P := P) n
  have hdupQ := profileVectorRat_duplicateProfileDisjoint (P := Q) m
  simpa [hvec, hdupP, hdupQ, add_comm, add_left_comm, add_assoc, mul_add, add_mul] using hsum

end DongLederer
