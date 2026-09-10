import ABCVoting.Existence.HarmonicEntropy.Payments
import ABCVoting.Existence.HarmonicEntropy.FillAt

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-- If the supporters of an unelected candidate hold at least q in reserves,
water filling followed by a convex mixture yields a feasible harmonic entropy gain
of at least q. -/
theorem exists_addition_allocation (inst : ABCInstance V C k) (W : Finset C)
    {q : ℝ} (hq : 0 < q) {x : Allocation V C} (hx : Feasible inst W q x)
    (hcanonical : ∀ i c, x i (some c) ≤ x i none) (d : C) (hd : d ∉ W)
    (hres : q ≤ ∑ i ∈ inst.supporters d, x i none) :
    ∃ z, Feasible inst (insert d W) q z ∧ allocationEntropy x + q ≤ allocationEntropy z := by
  classical
  let R : ℝ := ∑ i ∈ inst.supporters d, x i none
  have hR : 0 < R := hq.trans_le hres
  let θ := q / R
  have hθ : 0 ≤ θ := div_nonneg hq.le hR.le
  have hθ1 : θ ≤ 1 := (div_le_one hR).mpr hres
  have hθR : θ * R = q := div_mul_cancel₀ q (ne_of_gt hR)
  have hzero (i : V) : x i (some d) = 0 := hx.2.1 i d (Or.inl hd)
  have hmax (i : V) (a : Option C) : x i a ≤ x i none := by
    cases a with
    | none => exact le_rfl
    | some c => exact hcanonical i c
  have hlevel (i : V) : level (x i) 1 ≤ x i none :=
    (level_antitone (x i) (show 0 ≤ 1 by omega)).trans
      ((level_zero_le_iff (x i) (hx.nonneg i none)).mpr (hmax i))
  let y : Allocation V C := fun i =>
    if d ∈ inst.approves i then fillAt (x i) (some d) else x i
  have hyprob (i : V) : IsProbabilityVector (y i) := by
    dsimp [y]
    split_ifs
    · exact probability_fillAt (hx.1 i) (some d) (hzero i)
    · exact hx.1 i
  have hyother (i : V) (c : C) (hc : c ≠ d) : y i (some c) ≤ x i (some c) := by
    dsimp [y]
    split_ifs
    · rw [fillAt_other _ _ _ (by simpa using hc)]
      exact min_le_left _ _
    · exact le_rfl
  have hyd : ∑ i, y i (some d) ≤ R := by
    calc
      _ ≤ ∑ i, if d ∈ inst.approves i then x i none else 0 := by
        apply sum_le_sum
        intro i _
        by_cases hi : d ∈ inst.approves i
        · simpa [y, hi] using hlevel i
        · simp [y, hi, hzero i]
      _ = R := by simp [R, ABCInstance.supporters, ABCInstance.voters, sum_filter]
  have hygain : allocationEntropy y = allocationEntropy x + R := by
    have heq (i : V) :
        harmonicEntropy (y i) = harmonicEntropy (x i) + if d ∈ inst.approves i then x i none else 0 := by
      by_cases hi : d ∈ inst.approves i
      · have hh := harmonicEntropy_fillAt (hx.1 i) (some d) (hzero i) none (hmax i)
        simpa [y, hi, add_comm] using (sub_eq_iff_eq_add.mp hh)
      · simp [y, hi]
    simp only [allocationEntropy, heq, sum_add_distrib]
    congr 1
    simp [R, ABCInstance.supporters, ABCInstance.voters, sum_filter]
  let z : Allocation V C := (1 - θ) • x + θ • y
  have hz : Feasible inst (insert d W) q z := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact convex_probabilityVectors (hx.1 i) (hyprob i) (sub_nonneg.mpr hθ1) hθ (by ring)
    · intro i c hc
      have hcx : x i (some c) = 0 := by
        apply hx.2.1 i c
        rcases hc with hc | hc
        · exact Or.inl (fun hcw => hc (mem_insert_of_mem hcw))
        · exact Or.inr hc
      have hcy : y i (some c) = 0 := by
        by_cases hcd : c = d
        · subst c
          have hnot : d ∉ inst.approves i := by
            rcases hc with hc | hc
            · exact False.elim (hc (mem_insert_self _ _))
            · exact hc
          simp [y, hnot, hcx]
        · exact le_antisymm ((hyother i c hcd).trans_eq hcx) ((hyprob i).1 _)
      simp [z, hcx, hcy]
    · intro c
      change ∑ i, ((1 - θ) * x i (some c) + θ * y i (some c)) ≤ q
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      by_cases hcd : c = d
      · subst c
        simp only [hzero, sum_const_zero, mul_zero, zero_add]
        exact (mul_le_mul_of_nonneg_left hyd hθ).trans_eq hθR
      · have hyc : ∑ i, y i (some c) ≤ q :=
          (sum_le_sum (fun i _ => hyother i c hcd)).trans (hx.2.2 c)
        have hxbound := mul_le_mul_of_nonneg_left (hx.2.2 c) (sub_nonneg.mpr hθ1)
        have hybound := mul_le_mul_of_nonneg_left hyc hθ
        nlinarith
  have hconcave : (1 - θ) * allocationEntropy x + θ * allocationEntropy y ≤
      allocationEntropy z := by
    simp only [allocationEntropy, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact concaveOn_harmonicEntropy.2 (hx.1 i) (hyprob i)
      (sub_nonneg.mpr hθ1) hθ (by ring)
  refine ⟨z, hz, ?_⟩
  rw [hygain] at hconcave
  nlinarith

/-- The committee value increases by at least q whenever the canonical
supporter reserves of an unelected candidate reach q. -/
theorem committeeValue_addition_bound (inst : ABCInstance V C k) (W : Finset C)
    {q : ℝ} (hq : 0 < q) {x : Allocation V C} (hx : Feasible inst W q x)
    (hoptimal : IsMaxOn allocationEntropy {y | Feasible inst W q y} x)
    (hcanonical : ∀ i c, x i (some c) ≤ x i none) (d : C) (hd : d ∉ W)
    (hres : q ≤ ∑ i ∈ inst.supporters d, x i none) :
    committeeValue inst W q + q ≤ committeeValue inst (insert d W) q := by
  obtain ⟨z, hz, hgain⟩ := exists_addition_allocation inst W hq hx hcanonical d hd hres
  rw [committeeValue_eq_of_optimal inst W q hx hoptimal]
  exact hgain.trans (allocationEntropy_le_committeeValue inst (insert d W) hq.le hz)

end ABCVoting.HarmonicEntropy

