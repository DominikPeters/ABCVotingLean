import Mathlib.Logic.Equiv.Nat
import Mathlib.Algebra.Ring.Rat

import ABCVoting.Characterizations.DongLederer.Vectors

open Finset

namespace DongLederer

open Profile

variable {C : Type*} [DecidableEq C]

/--
Sum two profiles on `ℕ` by tagging voters with `Sum.inl`/`Sum.inr`
and relabeling back to `ℕ` via `Equiv.natSumNatEquivNat`.
-/
def sumProfilesNat (P Q : Profile ℕ C) (hcand : P.candidates = Q.candidates) :
    Profile ℕ C :=
  Profile.relabelVoters Equiv.natSumNatEquivNat (Profile.sumProfiles P Q hcand)

@[simp] lemma sumProfilesNat_candidates (P Q : Profile ℕ C) (hcand : P.candidates = Q.candidates) :
    (sumProfilesNat P Q hcand).candidates = P.candidates := rfl

lemma profileVectorRat_sumProfilesNat (P Q : Profile ℕ C) (hcand : P.candidates = Q.candidates) :
    profileVectorRat (sumProfilesNat P Q hcand) =
      fun A => profileVectorRat P A + profileVectorRat Q A := by
  simp [sumProfilesNat, profileVectorRat_relabelVoters, profileVectorRat_sumProfiles]

/--
`duplicateProfileNat P n` is the profile obtained by summing `n+1` disjoint
copies of `P` (using `sumProfilesNat`).
-/
def duplicateProfileNatAux (P : Profile ℕ C) :
    ℕ → {Q : Profile ℕ C // Q.candidates = P.candidates}
  | 0 => ⟨P, rfl⟩
  | n + 1 =>
      let Q := duplicateProfileNatAux P n
      ⟨sumProfilesNat P Q.1 (by simpa [Q.2]),
        by
          simp [sumProfilesNat_candidates]⟩

def duplicateProfileNat (P : Profile ℕ C) (n : ℕ) : Profile ℕ C :=
  (duplicateProfileNatAux P n).1

@[simp] lemma duplicateProfileNat_candidates (P : Profile ℕ C) :
    ∀ n, (duplicateProfileNat P n).candidates = P.candidates
  | n => (duplicateProfileNatAux P n).2

@[simp] lemma duplicateProfileNat_succ (P : Profile ℕ C) (n : ℕ) :
    duplicateProfileNat P (n + 1) =
      sumProfilesNat P (duplicateProfileNat P n)
        (by simpa using (duplicateProfileNat_candidates (P := P) n)) := by
  rfl

lemma profileVectorRat_duplicateProfileNat (P : Profile ℕ C) :
    ∀ n, profileVectorRat (duplicateProfileNat P n) =
      fun A => ((n + 1 : ℕ) : ℚ) * profileVectorRat P A
  | 0 => by
      funext A
      simp [duplicateProfileNat, duplicateProfileNatAux, profileVectorRat]
  | n + 1 => by
      funext A
      have hsum :=
        profileVectorRat_sumProfilesNat (P := P) (Q := duplicateProfileNat P n)
          (hcand := by
            simpa [duplicateProfileNat_candidates (P := P) n])
      have hsumA :
          profileVectorRat (duplicateProfileNat P (n + 1)) A =
            profileVectorRat P A + profileVectorRat (duplicateProfileNat P n) A := by
        simpa using congrArg (fun f => f A) hsum
      have hind := profileVectorRat_duplicateProfileNat (P := P) n
      calc
        profileVectorRat (duplicateProfileNat P (n + 1)) A
            = profileVectorRat P A + profileVectorRat (duplicateProfileNat P n) A := hsumA
        _ = profileVectorRat P A + ((n + 1 : ℕ) : ℚ) * profileVectorRat P A := by
            simpa using congrArg (fun f => f A) hind
        _ = (1 + ((n + 1 : ℕ) : ℚ)) * profileVectorRat P A := by
            calc
              profileVectorRat P A + ((n + 1 : ℕ) : ℚ) * profileVectorRat P A
                  = (1 : ℚ) * profileVectorRat P A + ((n + 1 : ℕ) : ℚ) * profileVectorRat P A := by
                      simp
              _ = (1 + ((n + 1 : ℕ) : ℚ)) * profileVectorRat P A := by
                      rw [← add_mul]
        _ = ((n + 2 : ℕ) : ℚ) * profileVectorRat P A := by
            have hnat : (1 : ℚ) + ((n + 1 : ℕ) : ℚ) = ((n + 2 : ℕ) : ℚ) := by
              exact_mod_cast (show (1 + (n + 1) : ℕ) = n + 2 by omega)
            exact congrArg (fun t : ℚ => t * profileVectorRat P A) hnat

end DongLederer
