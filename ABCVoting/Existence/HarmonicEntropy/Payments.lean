import ABCVoting.Basic
import ABCVoting.Existence.HarmonicEntropy.Regularity
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Function

/-!
# Feasible payments for an approval election

All committees use the same coordinate space. The `none` coordinate is a
voter's reserve, and `some c` is her payment to candidate `c`. Payments outside
the approved elected candidates are zero.
-/

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

abbrev Allocation (V C : Type*) := V → Option C → ℝ

/-- Unit voter budgets, approved elected support, and candidate capacities. -/
def Feasible (inst : ABCInstance V C k) (W : Finset C) (q : ℝ)
    (x : Allocation V C) : Prop :=
  (∀ i, IsProbabilityVector (x i)) ∧
  (∀ i c, c ∉ W ∨ c ∉ inst.approves i → x i (some c) = 0) ∧
  (∀ c, ∑ i, x i (some c) ≤ q)

lemma Feasible.nonneg {inst : ABCInstance V C k} {W : Finset C} {q : ℝ}
    {x : Allocation V C} (hx : Feasible inst W q x) (i : V) (a : Option C) :
    0 ≤ x i a := hx.1 i |>.1 a

lemma Feasible.coordinate_le_one {inst : ABCInstance V C k} {W : Finset C} {q : ℝ}
    {x : Allocation V C} (hx : Feasible inst W q x) (i : V) (a : Option C) :
    x i a ≤ 1 := by
  rw [← (hx.1 i).2]
  exact single_le_sum (fun b _ => hx.nonneg i b) (mem_univ a)

/-- Keeping every budget in reserve is feasible at any nonnegative quota. -/
lemma feasible_nonempty (inst : ABCInstance V C k) (W : Finset C) {q : ℝ}
    (hq : 0 ≤ q) : {x | Feasible inst W q x}.Nonempty := by
  classical
  refine ⟨fun _ a => if a = none then 1 else 0, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro a
      positivity
    · simp
  · intro i c _
    simp
  · intro c
    simpa using hq

lemma isClosed_feasible (inst : ABCInstance V C k) (W : Finset C) (q : ℝ) :
    IsClosed {x | Feasible inst W q x} := by
  unfold Feasible IsProbabilityVector
  simp only [Set.setOf_and, Set.setOf_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro i
    apply IsClosed.inter
    · apply isClosed_iInter
      intro a
      exact isClosed_le continuous_const ((continuous_apply a).comp (continuous_apply i))
    · apply isClosed_eq _ continuous_const
      fun_prop
  · apply IsClosed.inter
    · apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro c
      apply isClosed_iInter
      intro _
      exact isClosed_eq ((continuous_apply (some c)).comp (continuous_apply i)) continuous_const
    · apply isClosed_iInter
      intro c
      apply isClosed_le _ continuous_const
      fun_prop

lemma isCompact_feasible (inst : ABCInstance V C k) (W : Finset C) (q : ℝ) :
    IsCompact {x | Feasible inst W q x} := by
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : Allocation V C) 1)).of_isClosed_subset
    (isClosed_feasible inst W q)
  intro x hx
  exact ⟨fun i a => hx.nonneg i a, fun i a => hx.coordinate_le_one i a⟩

lemma convex_feasible (inst : ABCInstance V C k) (W : Finset C) (q : ℝ) :
    Convex ℝ {x | Feasible inst W q x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · intro i
    constructor
    · intro c
      exact add_nonneg (mul_nonneg ha (hx.nonneg i c)) (mul_nonneg hb (hy.nonneg i c))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
        (hx.1 i).2, (hy.1 i).2, mul_one, hab]
  · intro i c hc
    simp [hx.2.1 i c hc, hy.2.1 i c hc]
  · intro c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hx.2.2 c) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2.2 c) hb
    calc
      _ ≤ a * q + b * q := add_le_add h1 h2
      _ = q := by rw [← add_mul, hab, one_mul]

/-- The total harmonic entropy of an allocation. -/
noncomputable def allocationEntropy (x : Allocation V C) : ℝ :=
  ∑ i, harmonicEntropy (x i)

/-- The secondary objective used to select canonical optimal payments. -/
noncomputable def allocationSquareSum (x : Allocation V C) : ℝ :=
  ∑ i, ∑ a, (x i a) ^ 2

lemma continuousOn_allocationEntropy (inst : ABCInstance V C k) (W : Finset C) (q : ℝ) :
    ContinuousOn allocationEntropy {x | Feasible inst W q x} := by
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_harmonicEntropy.comp (continuous_apply i).continuousOn
  intro x hx
  exact hx.1 i

lemma concaveOn_allocationEntropy (inst : ABCInstance V C k) (W : Finset C) (q : ℝ) :
    ConcaveOn ℝ {x | Feasible inst W q x} allocationEntropy := by
  refine ⟨convex_feasible inst W q, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [allocationEntropy, smul_eq_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact concaveOn_harmonicEntropy.2 (hx.1 i) (hy.1 i) ha hb hab

omit [DecidableEq V] [DecidableEq C] in
lemma continuous_allocationSquareSum : Continuous (allocationSquareSum : Allocation V C → ℝ) := by
  unfold allocationSquareSum
  fun_prop

/-- An optimal allocation exists at every nonnegative quota. -/
lemma exists_optimal_allocation (inst : ABCInstance V C k) (W : Finset C) {q : ℝ}
    (hq : 0 ≤ q) :
    ∃ x, Feasible inst W q x ∧ IsMaxOn allocationEntropy {y | Feasible inst W q y} x := by
  exact (isCompact_feasible inst W q).exists_isMaxOn (feasible_nonempty inst W hq)
    (continuousOn_allocationEntropy inst W q)

/-- Among harmonic entropy maximizers, the squared coordinate sum attains a minimum. -/
lemma exists_optimal_min_square (inst : ABCInstance V C k) (W : Finset C) {q : ℝ}
    (hq : 0 ≤ q) :
    ∃ x, Feasible inst W q x ∧
      IsMaxOn allocationEntropy {y | Feasible inst W q y} x ∧
      IsMinOn allocationSquareSum
        {y | Feasible inst W q y ∧ allocationEntropy y = allocationEntropy x} x := by
  obtain ⟨x, hx, hmax⟩ := exists_optimal_allocation inst W hq
  let S := {y | Feasible inst W q y ∧ allocationEntropy y = allocationEntropy x}
  have hSclosed : IsClosed S :=
    (continuousOn_allocationEntropy inst W q).preimage_isClosed_of_isClosed
      (isClosed_feasible inst W q) isClosed_singleton
  have hScompact : IsCompact S :=
    (isCompact_feasible inst W q).of_isClosed_subset hSclosed (fun y hy => hy.1)
  obtain ⟨z, hz, hmin⟩ := hScompact.exists_isMinOn ⟨x, hx, rfl⟩
    continuous_allocationSquareSum.continuousOn
  refine ⟨z, hz.1, ?_, ?_⟩
  · intro y hy
    rw [hz.2]
    exact hmax hy
  · intro y hy
    apply hmin
    exact ⟨hy.1, hy.2.trans hz.2⟩

/-- The optimal harmonic entropy attainable by a committee at the chosen quota. -/
noncomputable def committeeValue (inst : ABCInstance V C k) (W : Finset C) (q : ℝ) : ℝ :=
  sSup (allocationEntropy '' {x | Feasible inst W q x})

lemma committeeValue_eq_of_optimal (inst : ABCInstance V C k) (W : Finset C) (q : ℝ)
    {x : Allocation V C} (hx : Feasible inst W q x)
    (hmax : IsMaxOn allocationEntropy {y | Feasible inst W q y} x) :
    committeeValue inst W q = allocationEntropy x := by
  have hmem : allocationEntropy x ∈ allocationEntropy '' {y | Feasible inst W q y} :=
    ⟨x, hx, rfl⟩
  have hbound : ∀ z ∈ allocationEntropy '' {y | Feasible inst W q y},
      z ≤ allocationEntropy x := by
    rintro z ⟨y, hy, rfl⟩
    exact hmax hy
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbound) (le_csSup ⟨_, hbound⟩ hmem)

lemma allocationEntropy_le_committeeValue (inst : ABCInstance V C k) (W : Finset C)
    {q : ℝ} (hq : 0 ≤ q) {x : Allocation V C} (hx : Feasible inst W q x) :
    allocationEntropy x ≤ committeeValue inst W q := by
  obtain ⟨z, hz, hmax⟩ := exists_optimal_allocation inst W hq
  rw [committeeValue_eq_of_optimal inst W q hz hmax]
  exact hmax hx

end ABCVoting.HarmonicEntropy
