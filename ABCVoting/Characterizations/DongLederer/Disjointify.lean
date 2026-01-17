import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Basic

import ABCVoting.Characterizations.DongLederer.Profiles

open Finset

namespace DongLederer

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

namespace NatDisjointify

/--
For a nonempty finite set `S` of naturals and `n`, pick a fresh block of `n` numbers
strictly above `max S`.
-/
def freshSet (S : Finset ℕ) (hS : S.Nonempty) (n : ℕ) : Finset ℕ :=
  let m := S.max' hS + 1
  (Finset.range n).image (fun i => m + i)

lemma card_freshSet (S : Finset ℕ) (hS : S.Nonempty) (n : ℕ) :
    (freshSet S hS n).card = n := by
  classical
  unfold freshSet
  have h_inj : Function.Injective (fun i => S.max' hS + 1 + i) := by
    intro a b h
    exact Nat.add_left_cancel h
  simpa using
    (Finset.card_image_of_injective (s := Finset.range n)
      (f := fun i => S.max' hS + 1 + i) h_inj)

lemma mem_freshSet_iff (S : Finset ℕ) (hS : S.Nonempty) (n : ℕ) (x : ℕ) :
    x ∈ freshSet S hS n ↔ ∃ i < n, x = S.max' hS + 1 + i := by
  classical
  unfold freshSet
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using (Finset.mem_range.mp hi), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)

lemma disjoint_freshSet (S : Finset ℕ) (hS : S.Nonempty) (n : ℕ) :
    Disjoint S (freshSet S hS n) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro x hxS hxF
  rcases (mem_freshSet_iff S hS n x).1 hxF with ⟨i, hi, hxEq⟩
  have hxle : x ≤ S.max' hS := by
    simpa using (Finset.le_max' (s := S) x hxS)
  have hxlt : x < S.max' hS + 1 := Nat.lt_succ_of_le hxle
  have hxge : S.max' hS + 1 ≤ x := by
    have h := Nat.le_add_right (S.max' hS + 1) i
    simpa [hxEq, Nat.add_assoc] using h
  exact (Nat.not_lt_of_ge hxge hxlt).elim

-- ============================================================================
-- Permute a finite set onto a fresh set
-- ============================================================================

/-- An equivalence between the subtype `S` and `T`, assuming equal cardinals. -/
noncomputable def equivBetween (S T : Finset ℕ) (hcard : S.card = T.card) :
    {x // x ∈ S} ≃ {x // x ∈ T} := by
  classical
  let n := S.card
  have hS : S.card = n := rfl
  have hT : T.card = n := by
    simpa [n] using hcard.symm
  let eS : Fin n ≃ {x // x ∈ S} := (S.orderIsoOfFin (k := n) hS).toEquiv
  let eT : Fin n ≃ {x // x ∈ T} := (T.orderIsoOfFin (k := n) hT).toEquiv
  exact eS.symm.trans eT

/--
Swap elements between two disjoint finite sets `S` and `T` using an equivalence `e`.
Elements outside `S ∪ T` are fixed.
-/
noncomputable def swapBy (S T : Finset ℕ) (e : {x // x ∈ S} ≃ {x // x ∈ T}) (x : ℕ) : ℕ :=
  if hS : x ∈ S then (e ⟨x, hS⟩).1
  else if hT : x ∈ T then (e.symm ⟨x, hT⟩).1
  else x

lemma swapBy_apply_left (S T : Finset ℕ) (e : {x // x ∈ S} ≃ {x // x ∈ T})
    {x : ℕ} (hx : x ∈ S) :
    swapBy S T e x = (e ⟨x, hx⟩).1 := by
  simp [swapBy, hx]

lemma swapBy_apply_right (S T : Finset ℕ) (e : {x // x ∈ S} ≃ {x // x ∈ T})
    {x : ℕ} (hxS : x ∉ S) (hxT : x ∈ T) :
    swapBy S T e x = (e.symm ⟨x, hxT⟩).1 := by
  simp [swapBy, hxS, hxT]

lemma swapBy_involutive (S T : Finset ℕ) (e : {x // x ∈ S} ≃ {x // x ∈ T})
    (hdis : Disjoint S T) : Function.Involutive (swapBy S T e) := by
  classical
  intro x
  by_cases hxS : x ∈ S
  · have hxT : x ∉ T := by
      intro hxT
      exact (Finset.disjoint_left.mp hdis) hxS hxT
    have hy : swapBy S T e x = (e ⟨x, hxS⟩).1 := by
      simp [swapBy, hxS]
    have hyT : swapBy S T e x ∈ T := by
      simpa [swapBy, hxS] using (e ⟨x, hxS⟩).property
    have hyS : swapBy S T e x ∉ S := by
      intro hyS
      exact (Finset.disjoint_left.mp hdis) hyS hyT
    calc
      swapBy S T e (swapBy S T e x)
          = (e.symm ⟨swapBy S T e x, hyT⟩).1 := by
              simpa using
                (swapBy_apply_right (S := S) (T := T) (e := e) (x := swapBy S T e x) hyS hyT)
      _ = x := by
              have hsub :
                  (⟨swapBy S T e x, hyT⟩ : {x // x ∈ T}) = e ⟨x, hxS⟩ := by
                    apply Subtype.ext
                    exact hy
              have hback : (e.symm (e ⟨x, hxS⟩)).1 = x := by
                simpa using congrArg Subtype.val (e.symm_apply_apply ⟨x, hxS⟩)
              simpa [hsub] using hback
  · by_cases hxT : x ∈ T
    · have hy : swapBy S T e x = (e.symm ⟨x, hxT⟩).1 := by
        simp [swapBy, hxS, hxT]
      have hyS : swapBy S T e x ∈ S := by
        simpa [swapBy, hxS, hxT] using (e.symm ⟨x, hxT⟩).property
      have hyT : swapBy S T e x ∉ T := by
        intro hyT
        exact (Finset.disjoint_left.mp hdis) hyS hyT
      calc
        swapBy S T e (swapBy S T e x)
            = (e ⟨swapBy S T e x, hyS⟩).1 := by
                simpa using
                  (swapBy_apply_left (S := S) (T := T) (e := e) (x := swapBy S T e x) hyS)
        _ = x := by
                have hsub :
                    (⟨swapBy S T e x, hyS⟩ : {x // x ∈ S}) = e.symm ⟨x, hxT⟩ := by
                      apply Subtype.ext
                      exact hy
                have hback : (e (e.symm ⟨x, hxT⟩)).1 = x := by
                      simpa using congrArg Subtype.val (e.apply_symm_apply ⟨x, hxT⟩)
                simpa [hsub] using hback
    · simp [swapBy, hxS, hxT]

noncomputable def swapPerm (S T : Finset ℕ) (e : {x // x ∈ S} ≃ {x // x ∈ T})
    (hdis : Disjoint S T) : Equiv.Perm ℕ :=
  (swapBy_involutive S T e hdis).toPerm (swapBy S T e)

lemma image_swapPerm_left (S T : Finset ℕ) (e : {x // x ∈ S} ≃ {x // x ∈ T})
    (hdis : Disjoint S T) :
    S.image (swapPerm S T e hdis) = T := by
  classical
  ext y
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hyT : swapBy S T e x ∈ T := by
      simpa [swapPerm, swapBy, hx] using (e ⟨x, hx⟩).property
    simpa [swapPerm] using hyT
  · intro hy
    refine Finset.mem_image.mpr ?_
    refine ⟨(e.symm ⟨y, hy⟩).1, ?_, ?_⟩
    · exact (e.symm ⟨y, hy⟩).property
    · have hxS : (e.symm ⟨y, hy⟩).1 ∈ S :=
        (e.symm ⟨y, hy⟩).property
      have hxT : (e.symm ⟨y, hy⟩).1 ∉ T := by
        intro hxT
        exact (Finset.disjoint_left.mp hdis) hxS hxT
      have happly :
          swapBy S T e (e.symm ⟨y, hy⟩).1 =
            (e ⟨(e.symm ⟨y, hy⟩).1, hxS⟩).1 := by
        simp [swapBy, hxS]
      have hsymm : e ⟨(e.symm ⟨y, hy⟩).1, hxS⟩ = ⟨y, hy⟩ := by
        exact e.apply_symm_apply ⟨y, hy⟩
      simpa [swapPerm, happly] using congrArg Subtype.val hsymm

end NatDisjointify

-- ============================================================================
-- Disjointify profiles on ℕ
-- ============================================================================

open Profile

variable {C : Type*} [DecidableEq C]

def votersUnionNonempty (P Q : Profile ℕ C) : (P.voters ∪ Q.voters).Nonempty := by
  rcases P.voters_nonempty with ⟨v, hv⟩
  exact ⟨v, Finset.mem_union.mpr (Or.inl hv)⟩

noncomputable def freshVoters (P Q : Profile ℕ C) : Finset ℕ :=
  NatDisjointify.freshSet (P.voters ∪ Q.voters) (votersUnionNonempty P Q) Q.voters.card

lemma freshVoters_disjoint_union (P Q : Profile ℕ C) :
    Disjoint (P.voters ∪ Q.voters) (freshVoters P Q) := by
  classical
  simpa [freshVoters, votersUnionNonempty] using
    (NatDisjointify.disjoint_freshSet (P.voters ∪ Q.voters) (votersUnionNonempty P Q)
      Q.voters.card)

noncomputable def disjointifyPerm (P Q : Profile ℕ C) : Equiv.Perm ℕ := by
  classical
  let T : Finset ℕ := freshVoters P Q
  have hcard : Q.voters.card = T.card := by
    simpa [T, freshVoters, votersUnionNonempty] using
      (NatDisjointify.card_freshSet (P.voters ∪ Q.voters) (votersUnionNonempty P Q)
        Q.voters.card).symm
  have hdisBT : Disjoint (P.voters ∪ Q.voters) T := freshVoters_disjoint_union P Q
  have hdis : Disjoint Q.voters T := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxQ hxT
    have hxB : x ∈ P.voters ∪ Q.voters := by
      exact Finset.mem_union.mpr (Or.inr hxQ)
    exact (Finset.disjoint_left.mp hdisBT) hxB hxT
  let e := NatDisjointify.equivBetween Q.voters T hcard
  exact NatDisjointify.swapPerm Q.voters T e hdis

lemma disjointifyPerm_image (P Q : Profile ℕ C) :
    Q.voters.image (disjointifyPerm P Q) = freshVoters P Q := by
  classical
  unfold disjointifyPerm
  simp [NatDisjointify.image_swapPerm_left, freshVoters]

noncomputable def disjointify (P Q : Profile ℕ C) : Profile ℕ C :=
  Profile.permuteVoters (disjointifyPerm P Q) Q

lemma disjointify_voters (P Q : Profile ℕ C) :
    (disjointify P Q).voters = freshVoters P Q := by
  classical
  simpa [disjointify] using (disjointifyPerm_image P Q)

lemma disjointify_disjoint (P Q : Profile ℕ C) :
    Profile.Disjoint P (disjointify P Q) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro x hxP hxT
  have hdis : Disjoint (P.voters ∪ Q.voters) (freshVoters P Q) :=
    freshVoters_disjoint_union P Q
  have hxB : x ∈ P.voters ∪ Q.voters := by
    exact Finset.mem_union.mpr (Or.inl hxP)
  have hxT' : x ∈ freshVoters P Q := by
    simpa [disjointify_voters] using hxT
  exact (Finset.disjoint_left.mp hdis) hxB hxT'

end DongLederer
