import ABCVoting.Existence.HarmonicEntropy.Payments
import ABCVoting.Existence.HarmonicEntropy.Symmetry

/-!
# Canonical optimal payments

Among harmonic entropy maximizers, minimizing the sum of squared payments selects an
allocation whose payments lie below reserves. On every slack elected candidate,
approving voters pay exactly their reserves. A transfer toward equality improves
the quadratic objective and cannot decrease the symmetric concave harmonic entropy.
-/

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Move mass from coordinate `b` to coordinate `a`. -/
def balance (v : ι → ℝ) (a b : ι) (δ : ℝ) : ι → ℝ :=
  fun j => v j + (if j = a then δ else 0) - (if j = b then δ else 0)

omit [Fintype ι] in
lemma balance_eq_mix (v : ι → ℝ) (a b : ι) {δ : ℝ}
    (hgap : v a < v b) :
    balance v a b δ = (1 - δ / (v b - v a)) • v +
      (δ / (v b - v a)) • (v ∘ Equiv.swap a b) := by
  have hab : a ≠ b := by intro h; subst b; exact lt_irrefl _ hgap
  have hne : v b - v a ≠ 0 := by linarith
  funext j
  by_cases ha : j = a
  · subst j
    simp [balance, hab]
    field_simp
    ring
  · by_cases hb : j = b
    · subst j
      simp [balance, ha]
      field_simp
      ring
    · simp [balance, ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
      ring

lemma balance_probability {v : ι → ℝ} (hv : IsProbabilityVector v)
    (a b : ι) {δ : ℝ} (hgap : v a < v b) (hδ : 0 ≤ δ)
    (hle : δ ≤ v b - v a) : IsProbabilityVector (balance v a b δ) := by
  have hswap : IsProbabilityVector (v ∘ Equiv.swap a b) :=
    ⟨fun j => hv.1 _, (Equiv.sum_comp (Equiv.swap a b) v).trans hv.2⟩
  rw [balance_eq_mix v a b hgap]
  apply convex_probabilityVectors hv hswap
  · have := (div_le_one (by linarith : 0 < v b - v a)).mpr hle
    linarith
  · exact div_nonneg hδ (by linarith)
  · ring

lemma harmonicEntropy_le_balance {v : ι → ℝ} (hv : IsProbabilityVector v)
    (a b : ι) {δ : ℝ} (hgap : v a < v b) (hδ : 0 ≤ δ)
    (hle : δ ≤ v b - v a) : harmonicEntropy v ≤ harmonicEntropy (balance v a b δ) := by
  have hswap : IsProbabilityVector (v ∘ Equiv.swap a b) :=
    ⟨fun j => hv.1 _, (Equiv.sum_comp (Equiv.swap a b) v).trans hv.2⟩
  have ha : 0 ≤ 1 - δ / (v b - v a) := by
    have := (div_le_one (by linarith : 0 < v b - v a)).mpr hle
    linarith
  have hb : 0 ≤ δ / (v b - v a) := div_nonneg hδ (by linarith)
  have h := concaveOn_harmonicEntropy.2 hv hswap ha hb (by ring)
  rw [harmonicEntropy_swap] at h
  rw [balance_eq_mix v a b hgap]
  simpa only [smul_eq_mul, sub_mul, one_mul, sub_add_cancel] using h

lemma squareSum_balance_lt (v : ι → ℝ) (a b : ι) {δ : ℝ}
    (hgap : v a < v b) (hδ : 0 < δ) (hle : δ < v b - v a) :
    (∑ j, (balance v a b δ j)^2) < ∑ j, (v j)^2 := by
  have hab : a ≠ b := by intro h; subst b; exact lt_irrefl _ hgap
  have hpoint (j : ι) :
      (balance v a b δ j)^2 - (v j)^2 =
        (if j = a then 2 * v a * δ + δ^2 else 0) +
        (if j = b then -2 * v b * δ + δ^2 else 0) := by
    by_cases ha : j = a
    · subst j; simp [balance, hab]; ring
    · by_cases hb : j = b
      · subst j; simp [balance, ha]; ring
      · simp [balance, ha, hb]
  have hdiff : (∑ j, (balance v a b δ j)^2) - (∑ j, (v j)^2) =
      2 * δ * (v a - v b + δ) := by
    rw [← sum_sub_distrib]
    simp_rw [hpoint]
    simp [sum_add_distrib]
    ring
  have hneg := mul_neg_of_pos_of_neg (by positivity : 0 < 2 * δ)
    (by linarith : v a - v b + δ < 0)
  linarith

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-- Transfer mass between two coordinates in one voter's row. -/
def rowBalance (x : Allocation V C) (i : V) (a b : Option C) (δ : ℝ) : Allocation V C :=
  fun i' j => x i' j +
    if i' = i then (if j = a then δ else 0) - (if j = b then δ else 0) else 0

omit [Fintype V] [Fintype C] in
lemma rowBalance_self (x : Allocation V C) (i : V) (a b : Option C) (δ : ℝ) :
    rowBalance x i a b δ i = balance (x i) a b δ := by
  ext j
  simp [rowBalance, balance]
  ring

omit [Fintype V] [Fintype C] in
lemma rowBalance_other (x : Allocation V C) (i : V) (a b : Option C) (δ : ℝ)
    {i' : V} (hi : i' ≠ i) : rowBalance x i a b δ i' = x i' := by
  ext j
  simp [rowBalance, hi]

omit [Fintype C] in
lemma rowBalance_column (x : Allocation V C) (i : V) (a b : Option C) (δ : ℝ)
    (j : Option C) :
    (∑ i', rowBalance x i a b δ i' j) =
      (∑ i', x i' j) + (if j = a then δ else 0) - (if j = b then δ else 0) := by
  simp [rowBalance, sum_add_distrib]
  ring

/-- A feasible transfer from a larger coordinate to a smaller one contradicts
secondary quadratic minimality among harmonic entropy maximizers. -/
lemma not_feasible_rowBalance
    {inst : ABCInstance V C k} {W : Finset C} {q : ℝ} {x : Allocation V C}
    (hx : Feasible inst W q x)
    (hmax : IsMaxOn allocationEntropy {y | Feasible inst W q y} x)
    (hmin : IsMinOn allocationSquareSum
      {y | Feasible inst W q y ∧ allocationEntropy y = allocationEntropy x} x)
    (i : V) (a b : Option C) {δ : ℝ}
    (hgap : x i a < x i b) (hδ : 0 < δ) (hle : δ < x i b - x i a) :
    ¬Feasible inst W q (rowBalance x i a b δ) := by
  intro ht
  have hp : allocationEntropy x ≤ allocationEntropy (rowBalance x i a b δ) := by
    apply sum_le_sum
    intro i' _
    by_cases hi : i' = i
    · subst i'
      rw [rowBalance_self]
      exact harmonicEntropy_le_balance (hx.1 i) a b hgap hδ.le hle.le
    · rw [rowBalance_other x i a b δ hi]
  have heq := le_antisymm (hmax ht) hp
  have hsq : allocationSquareSum (rowBalance x i a b δ) < allocationSquareSum x := by
    apply sum_lt_sum
    · intro i' _
      by_cases hi : i' = i
      · subst i'
        rw [rowBalance_self]
        exact (squareSum_balance_lt (x i) a b hgap hδ hle).le
      · rw [rowBalance_other x i a b δ hi]
    · refine ⟨i, mem_univ i, ?_⟩
      rw [rowBalance_self]
      exact squareSum_balance_lt (x i) a b hgap hδ hle
  exact (not_lt_of_ge (hmin ⟨ht, heq⟩)) hsq

/-- Canonical maximizing payments place no payment above its voter's reserve;
on a slack elected candidate, every approving voter pays exactly her reserve. -/
theorem exists_canonical_optimal (inst : ABCInstance V C k) (W : Finset C) {q : ℝ}
    (hq : 0 ≤ q) :
    ∃ x, Feasible inst W q x ∧
      IsMaxOn allocationEntropy {y | Feasible inst W q y} x ∧
      (∀ i c, x i (some c) ≤ x i none) ∧
      (∀ c ∈ W, (∑ i, x i (some c)) < q →
        ∀ i, c ∈ inst.approves i → x i (some c) = x i none) := by
  obtain ⟨x, hx, hmax, hmin⟩ := exists_optimal_min_square inst W hq
  have hle (i : V) (c : C) : x i (some c) ≤ x i none := by
    by_contra hnot
    have hgap : x i none < x i (some c) := lt_of_not_ge hnot
    let δ := (x i (some c) - x i none) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hδgap : δ < x i (some c) - x i none := by dsimp [δ]; linarith
    apply not_feasible_rowBalance hx hmax hmin i none (some c) hgap hδ hδgap
    refine ⟨?_, ?_, ?_⟩
    · intro i'
      by_cases hi : i' = i
      · subst i'
        rw [rowBalance_self]
        exact balance_probability (hx.1 i) none (some c) hgap hδ.le hδgap.le
      · rw [rowBalance_other x i none (some c) δ hi]
        exact hx.1 i'
    · intro i' d hd
      by_cases hi : i' = i
      · subst i'
        have hdc : d ≠ c := by
          intro he
          subst d
          have hz := hx.2.1 i c hd
          linarith [hx.nonneg i none]
        simp [rowBalance, hdc, hx.2.1 i d hd]
      · simp [rowBalance, hi, hx.2.1 i' d hd]
    · intro d
      rw [rowBalance_column]
      by_cases hd : d = c
      · subst d
        simp
        linarith [hx.2.2 c]
      · simpa [hd] using hx.2.2 d
  refine ⟨x, hx, hmax, hle, ?_⟩
  intro c hc hslack i hic
  apply le_antisymm (hle i c)
  by_contra hnot
  have hgap : x i (some c) < x i none := lt_of_not_ge hnot
  let δ := min ((x i none - x i (some c)) / 2)
    ((q - ∑ i, x i (some c)) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδgap : δ < x i none - x i (some c) :=
    (min_le_left _ _).trans_lt (by linarith)
  have hδcap : δ ≤ (q - ∑ i, x i (some c)) / 2 := min_le_right _ _
  apply not_feasible_rowBalance hx hmax hmin i (some c) none hgap hδ hδgap
  refine ⟨?_, ?_, ?_⟩
  · intro i'
    by_cases hi : i' = i
    · subst i'
      rw [rowBalance_self]
      exact balance_probability (hx.1 i) (some c) none hgap hδ.le hδgap.le
    · rw [rowBalance_other x i (some c) none δ hi]
      exact hx.1 i'
  · intro i' d hd
    by_cases hi : i' = i
    · subst i'
      have hdc : d ≠ c := by
        intro he
        subst d
        exact hd.elim (fun h => h hc) (fun h => h hic)
      simp [rowBalance, hdc, hx.2.1 i d hd]
    · simp [rowBalance, hi, hx.2.1 i' d hd]
  · intro d
    rw [rowBalance_column]
    by_cases hd : d = c
    · subst d
      simp
      linarith
    · simpa [hd] using hx.2.2 d

/-- Property (O3): a canonical reserve is at least the reciprocal of the number
of approved winners plus the reserve coordinate. -/
lemma reserve_lower_bound {inst : ABCInstance V C k} {W : Finset C} {q : ℝ}
    {x : Allocation V C} (hx : Feasible inst W q x)
    (hcanonical : ∀ i c, x i (some c) ≤ x i none) (i : V) :
    1 / (((W ∩ inst.approves i).card : ℝ) + 1) ≤ x i none := by
  have hsum : (∑ c ∈ W ∩ inst.approves i, x i (some c)) = ∑ c, x i (some c) := by
    apply sum_subset (subset_univ _)
    intro c _ hc
    exact hx.2.1 i c (by simpa only [mem_inter, not_and_or] using hc)
  have hb : x i none + ∑ c ∈ W ∩ inst.approves i, x i (some c) = 1 := by
    rw [hsum]
    simpa only [Fintype.sum_option] using (hx.1 i).2
  have hbound : (∑ c ∈ W ∩ inst.approves i, x i (some c)) ≤
      ((W ∩ inst.approves i).card : ℝ) * x i none := by
    calc
      _ ≤ ∑ _c ∈ W ∩ inst.approves i, x i none :=
        sum_le_sum (fun c _ => hcanonical i c)
      _ = _ := by simp
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((W ∩ inst.approves i).card : ℝ) + 1)).mpr
  nlinarith

/-- The paper's optimal payment-system lemma, including all of (O1)--(O3). -/
theorem exists_optimal_payment_system (inst : ABCInstance V C k) (W : Finset C)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ x, Feasible inst W q x ∧
      IsMaxOn allocationEntropy {y | Feasible inst W q y} x ∧
      (∀ i c, x i (some c) ≤ x i none) ∧
      (∀ c ∈ W, (∑ i, x i (some c)) < q →
        ∀ i, c ∈ inst.approves i → x i (some c) = x i none) ∧
      (∀ i, 1 / (((W ∩ inst.approves i).card : ℝ) + 1) ≤ x i none) := by
  obtain ⟨x, hx, hmax, hcanonical, hslack⟩ := exists_canonical_optimal inst W hq
  exact ⟨x, hx, hmax, hcanonical, hslack, reserve_lower_bound hx hcanonical⟩

end ABCVoting.HarmonicEntropy
