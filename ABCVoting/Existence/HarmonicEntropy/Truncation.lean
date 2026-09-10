import ABCVoting.Existence.HarmonicEntropy.EntropyBounds
import ABCVoting.Existence.HarmonicEntropy.Payments

/-!
# Truncating committee entropy

Zero coordinates do not contribute to the dimension in the entropy tail bound.
Restricting each payment row to its reserve and approved committee members yields
the error bound n k / (T + 1) for the optimal truncated committee objective.
-/

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma truncatedEntropy_comp_embedding (e : ι ↪ κ) (v : κ → ℝ)
    (hv : ∀ j, j ∉ Set.range e → v j = 0) (T : ℕ) :
    truncatedEntropy (v ∘ e) T = truncatedEntropy v T := by
  unfold truncatedEntropy entropyTerm
  simp_rw [level_comp_embedding e v hv]

/-- The truncation error depends on the number of active coordinates. -/
lemma truncatedEntropy_error_of_support {v : ι → ℝ} (hv : IsProbabilityVector v)
    (A : Finset ι) (hzero : ∀ i ∉ A, v i = 0) (T : ℕ) :
    0 ≤ harmonicEntropy v - truncatedEntropy v T ∧
      harmonicEntropy v - truncatedEntropy v T ≤
        ((A.card : ℝ) - 1) / ((T : ℝ) + 1) := by
  let e : A ↪ ι := Function.Embedding.subtype (· ∈ A)
  have he : ∀ j, j ∉ Set.range e → v j = 0 := by
    intro j hj
    apply hzero
    intro hja
    exact hj ⟨⟨j, hja⟩, rfl⟩
  have hp : IsProbabilityVector (v ∘ e) := by
    constructor
    · intro j; exact hv.1 _
    · change (∑ j : A, v j) = 1
      rw [sum_coe_sort]
      exact (sum_subset (subset_univ A) (fun j _ hj => hzero j hj)).trans hv.2
  have h := truncatedEntropy_error hp T
  simpa only [harmonicEntropy_comp_embedding e v he,
    truncatedEntropy_comp_embedding e v he, Fintype.card_coe] using h

lemma continuous_truncatedEntropy (T : ℕ) :
    Continuous (fun v : ι → ℝ => truncatedEntropy v T) := by
  apply continuous_finsetSum
  intro l _
  exact continuous_const.sub (continuous_level l)

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-- The active-coordinate bound for a voter's payment row. -/
lemma Feasible.truncatedEntropy_error {inst : ABCInstance V C k}
    {W : Finset C} {q : ℝ} {x : Allocation V C} (hx : Feasible inst W q x)
    (i : V) (T : ℕ) :
    0 ≤ harmonicEntropy (x i) - truncatedEntropy (x i) T ∧
      harmonicEntropy (x i) - truncatedEntropy (x i) T ≤
        ((W ∩ inst.approves i).card : ℝ) / ((T : ℝ) + 1) := by
  let A : Finset (Option C) := insert none ((W ∩ inst.approves i).image some)
  have hA : A.card = (W ∩ inst.approves i).card + 1 := by
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective C)]
  have hzero : ∀ a ∉ A, x i a = 0 := by
    intro a ha
    cases a with
    | none => exact False.elim (ha (mem_insert_self _ _))
    | some c =>
      apply hx.2.1
      have hc : c ∉ W ∩ inst.approves i := by
        intro hc
        apply ha
        exact mem_insert_of_mem (mem_image.mpr ⟨c, hc, rfl⟩)
      simpa only [mem_inter, not_and_or] using hc
  have h := truncatedEntropy_error_of_support (hx.1 i) A hzero T
  simpa only [hA, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h

/-- Total truncated entropy of a payment allocation. -/
noncomputable def truncatedAllocationEntropy (x : Allocation V C) (T : ℕ) : ℝ :=
  ∑ i, truncatedEntropy (x i) T

omit [DecidableEq V] [DecidableEq C] in
lemma continuous_truncatedAllocationEntropy (T : ℕ) :
    Continuous (fun x : Allocation V C => truncatedAllocationEntropy x T) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_truncatedEntropy T).comp (continuous_apply i)

/-- Uniform truncation error over all feasible allocations for a committee. -/
lemma Feasible.truncatedAllocationEntropy_error {inst : ABCInstance V C k}
    {W : Finset C} {q : ℝ} {x : Allocation V C} (hx : Feasible inst W q x) (T : ℕ) :
    0 ≤ allocationEntropy x - truncatedAllocationEntropy x T ∧
      allocationEntropy x - truncatedAllocationEntropy x T ≤
        (Fintype.card V : ℝ) * W.card / ((T : ℝ) + 1) := by
  simp only [allocationEntropy, truncatedAllocationEntropy, ← sum_sub_distrib]
  constructor
  · exact sum_nonneg (fun i _ => (hx.truncatedEntropy_error i T).1)
  · calc
      (∑ i, (harmonicEntropy (x i) - truncatedEntropy (x i) T)) ≤
          ∑ _i : V, (W.card : ℝ) / ((T : ℝ) + 1) := by
        apply sum_le_sum
        intro i _
        apply (hx.truncatedEntropy_error i T).2.trans
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast card_le_card (inter_subset_left : W ∩ inst.approves i ⊆ W)
      _ = _ := by simp [mul_div_assoc]

/-- The maximum attainable sum of truncated row entropies. -/
noncomputable def truncatedCommitteeValue (inst : ABCInstance V C k)
    (W : Finset C) (q : ℝ) (T : ℕ) : ℝ :=
  sSup ((fun x => truncatedAllocationEntropy x T) '' {x | Feasible inst W q x})

lemma exists_optimal_truncatedAllocation (inst : ABCInstance V C k)
    (W : Finset C) {q : ℝ} (hq : 0 ≤ q) (T : ℕ) :
    ∃ x, Feasible inst W q x ∧
      IsMaxOn (fun y => truncatedAllocationEntropy y T) {y | Feasible inst W q y} x := by
  exact (isCompact_feasible inst W q).exists_isMaxOn (feasible_nonempty inst W hq)
    (continuous_truncatedAllocationEntropy T).continuousOn

lemma truncatedCommitteeValue_eq_of_optimal (inst : ABCInstance V C k)
    (W : Finset C) (q : ℝ) (T : ℕ) {x : Allocation V C}
    (hx : Feasible inst W q x)
    (hmax : IsMaxOn (fun y => truncatedAllocationEntropy y T) {y | Feasible inst W q y} x) :
    truncatedCommitteeValue inst W q T = truncatedAllocationEntropy x T := by
  have hmem : truncatedAllocationEntropy x T ∈
      (fun y => truncatedAllocationEntropy y T) '' {y | Feasible inst W q y} :=
    ⟨x, hx, rfl⟩
  have hbound : ∀ z ∈ (fun y => truncatedAllocationEntropy y T) '' {y | Feasible inst W q y},
      z ≤ truncatedAllocationEntropy x T := by
    rintro z ⟨y, hy, rfl⟩
    exact hmax hy
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbound) (le_csSup ⟨_, hbound⟩ hmem)

/-- Maximizing truncated entropy approximates the full committee value within
the same uniform error as the individual allocation objectives. -/
theorem committeeValue_truncation_error (inst : ABCInstance V C k)
    (W : Finset C) {q : ℝ} (hq : 0 ≤ q) (T : ℕ) :
    0 ≤ committeeValue inst W q - truncatedCommitteeValue inst W q T ∧
      committeeValue inst W q - truncatedCommitteeValue inst W q T ≤
        (Fintype.card V : ℝ) * W.card / ((T : ℝ) + 1) := by
  obtain ⟨x, hx, hxmax⟩ := exists_optimal_allocation inst W hq
  obtain ⟨y, hy, hymax⟩ := exists_optimal_truncatedAllocation inst W hq T
  rw [committeeValue_eq_of_optimal inst W q hx hxmax,
    truncatedCommitteeValue_eq_of_optimal inst W q T hy hymax]
  have hex := hx.truncatedAllocationEntropy_error T
  have hey := hy.truncatedAllocationEntropy_error T
  have hxy : allocationEntropy y ≤ allocationEntropy x := hxmax hy
  have hyx : truncatedAllocationEntropy x T ≤ truncatedAllocationEntropy y T := hymax hx
  constructor <;> linarith [hex.2, hey.1]

/-- In particular, a size-k committee has error at most n k / (T + 1). -/
theorem committeeValue_truncation_error_of_card (inst : ABCInstance V C k)
    (W : Finset C) (hW : W.card = k) {q : ℝ} (hq : 0 ≤ q) (T : ℕ) :
    0 ≤ committeeValue inst W q - truncatedCommitteeValue inst W q T ∧
      committeeValue inst W q - truncatedCommitteeValue inst W q T ≤
        (Fintype.card V : ℝ) * k / ((T : ℝ) + 1) := by
  simpa only [hW] using committeeValue_truncation_error inst W hq T

end ABCVoting.HarmonicEntropy

