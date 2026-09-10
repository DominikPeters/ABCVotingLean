import ABCVoting.Existence.HarmonicEntropy.FillAt

/-!
# Reversing water filling in one payment row

A reserve and a family of equal payments can be redistributed over that family.
Removing a largest new payment and making it the reserve reverses water filling.
-/

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Delete `c`, put its auxiliary payment into reserve, and use the remaining
auxiliary payments on `T`. -/
def deleteRow (v : Option C → ℝ) (T : Finset C) (c : C) (s : C → ℝ) :
    Option C → ℝ
  | none => s c
  | some d => if d = c then 0 else if d ∈ T then s d else v (some d)

omit [Fintype C] in
@[simp] lemma deleteRow_none (v : Option C → ℝ) (T : Finset C) (c : C) (s : C → ℝ) :
    deleteRow v T c s none = s c := rfl

omit [Fintype C] in
@[simp] lemma deleteRow_same (v : Option C → ℝ) (T : Finset C) (c : C) (s : C → ℝ) :
    deleteRow v T c s (some c) = 0 := by simp [deleteRow]

omit [Fintype C] in
lemma deleteRow_other (v : Option C → ℝ) (T : Finset C) (c : C) (s : C → ℝ)
    (d : C) (hd : d ≠ c) :
    deleteRow v T c s (some d) = if d ∈ T then s d else v (some d) := by
  simp [deleteRow, hd]

/-- The deleted row is a probability vector and its exact harmonic entropy loss is
the auxiliary payment moved into reserve. -/
theorem deleteRow_probability_and_loss
    {v : Option C → ℝ} {T : Finset C} {c : C} {s : C → ℝ}
    (hv : IsProbabilityVector v) (hc : c ∈ T)
    (hvmax : ∀ a, v a ≤ v none)
    (hT : ∀ d ∈ T, v (some d) = v none)
    (hs0 : ∀ d, 0 ≤ s d) (hsupport : ∀ d ∉ T, s d = 0)
    (hlower : ∀ d ∈ T, v none ≤ s d)
    (hsum : ∑ d, s d = v none * ((T.card : ℝ) + 1))
    (hmax : ∀ d ∈ T, s d ≤ s c) :
    IsProbabilityVector (deleteRow v T c s) ∧
      harmonicEntropy v - harmonicEntropy (deleteRow v T c s) = s c := by
  have hsumT : ∑ d ∈ T, s d = v none * ((T.card : ℝ) + 1) := by
    rw [← hsum]
    exact sum_subset (subset_univ T) (fun d _ hd => hsupport d hd)
  have hcoord (d : C) :
      deleteRow v T c s (some d) =
        v (some d) + (if d ∈ T then s d - v none else 0) -
          (if d = c then s c else 0) := by
    by_cases hd : d = c
    · subst d; simp [deleteRow, hc, hT c hc]
    · by_cases hdt : d ∈ T
      · simp [deleteRow, hd, hdt, hT d hdt]
      · simp [deleteRow, hd, hdt]
  have hprob : IsProbabilityVector (deleteRow v T c s) := by
    constructor
    · intro a
      cases a with
      | none => exact hs0 c
      | some d => simp only [deleteRow]; split_ifs <;> first | positivity | exact hs0 d | exact hv.1 _
    · have hvsum := hv.2
      rw [Fintype.sum_option] at hvsum ⊢
      simp only [deleteRow_none]
      simp_rw [hcoord]
      simp only [sum_sub_distrib, sum_add_distrib]
      simp only [sum_ite_mem, sum_ite_eq', mem_univ, if_true, sum_sub_distrib,
        sum_const, nsmul_eq_mul]
      rw [univ_inter, hsumT]
      linarith
  have hexcess_coord (d : C) :
      max (deleteRow v T c s (some d) - v none) 0 =
        (if d ∈ T then s d - v none else 0) -
          (if d = c then s c - v none else 0) := by
    by_cases hd : d = c
    · subst d
      simp [deleteRow, hc, max_eq_right (neg_nonpos.mpr (hv.1 none))]
    · by_cases hdt : d ∈ T
      · simp [deleteRow, hd, hdt, max_eq_left (sub_nonneg.mpr (hlower d hdt))]
      · simp [deleteRow, hd, hdt, max_eq_right (sub_nonpos.mpr (hvmax (some d)))]
  have hexcess : excess (deleteRow v T c s) (v none) = v none := by
    simp only [excess, Fintype.sum_option, deleteRow_none]
    rw [max_eq_left (sub_nonneg.mpr (hlower c hc))]
    simp_rw [hexcess_coord]
    simp only [sum_sub_distrib, sum_ite_mem, sum_ite_eq', mem_univ, if_true,
      sum_const, nsmul_eq_mul]
    rw [univ_inter, hsumT]
    ring
  have hlevel : level (deleteRow v T c s) 1 = v none := by
    apply level_eq_of_excess_eq _ (by omega) (hv.1 none)
    simpa using hexcess
  have hfill : fillAt (deleteRow v T c s) (some c) = v := by
    funext a
    cases a with
    | none =>
      rw [fillAt_other _ _ _ (by simp), hlevel, deleteRow_none]
      exact min_eq_right (hlower c hc)
    | some d =>
      by_cases hd : d = c
      · subst d
        rw [fillAt_same, hlevel, hT c hc]
      · rw [fillAt_other _ _ _ (by simpa using hd), hlevel,
          deleteRow_other _ _ _ _ d hd]
        by_cases hdt : d ∈ T
        · simp [hdt, hT d hdt, min_eq_right (hlower d hdt)]
        · simp [hdt, min_eq_left (hvmax (some d))]
  have hrowmax (a : Option C) :
      deleteRow v T c s a ≤ deleteRow v T c s none := by
    cases a with
    | none => exact le_rfl
    | some d =>
      simp only [deleteRow]
      split_ifs with hd hdt
      · exact hs0 c
      · exact hmax d hdt
      · exact (hvmax (some d)).trans (hlower c hc)
  refine ⟨hprob, ?_⟩
  have h := harmonicEntropy_fillAt hprob (some c) (deleteRow_same v T c s) none hrowmax
  simpa only [hfill, deleteRow_none] using h

end ABCVoting.HarmonicEntropy

