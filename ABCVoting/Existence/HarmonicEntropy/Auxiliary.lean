import ABCVoting.Existence.HarmonicEntropy.Transportation

/-!
# Selecting candidates and transporting their supporters' reserves

This finite combinatorial argument is independent of committees and of the
water-filling harmonic entropy. A negative capacity defect has a nonempty minimizing
set. Comparing this set with its subsets yields the cuts needed to redistribute
reserves.
-/

namespace ABCVoting.HarmonicEntropy.Auxiliary

open Finset BigOperators

variable {I J : Type*} [Fintype I]

open Classical in
/-- Destinations in `G` allowed for source `i`. -/
noncomputable def neighbors (allowed : I → J → Prop) (G : Finset J) (i : I) :
    Finset J := G.filter (allowed i)

open Classical in
/-- Baseline payments and active reserves minus the available capacity. -/
noncomputable def defect (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (G : Finset J) : ℝ :=
  (∑ i, r i * ((neighbors allowed G i).card +
    if (neighbors allowed G i).Nonempty then 1 else 0)) - q * G.card

omit [Fintype I] in
open Classical in
@[simp] lemma neighbors_empty (allowed : I → J → Prop) (i : I) :
    neighbors allowed ∅ i = ∅ := by simp [neighbors]


open Classical in
/-- The paper's capacity surplus Γ: capacity left after the baseline payments
and every active supporter's reserve have been assigned to the set. -/
noncomputable def capacitySurplus (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (G : Finset J) : ℝ :=
  q * G.card - ∑ i, r i * ((neighbors allowed G i).card +
    if (neighbors allowed G i).Nonempty then 1 else 0)

/-- Capacity surplus and capacity defect use opposite sign conventions. -/
lemma capacitySurplus_eq_neg_defect (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (G : Finset J) :
    capacitySurplus allowed r q G = -defect allowed r q G := by
  unfold capacitySurplus defect
  ring

open Classical in
@[simp] lemma defect_empty (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ) :
    defect allowed r q ∅ = 0 := by simp [defect]

omit [Fintype I] in
open Classical in
lemma neighbors_mono (allowed : I → J → Prop) {H G : Finset J} (h : H ⊆ G)
    (i : I) : neighbors allowed H i ⊆ neighbors allowed G i :=
  filter_subset_filter _ h

omit [Fintype I] in
open Classical in
lemma neighbors_sdiff (allowed : I → J → Prop) (G H : Finset J) (i : I) :
    neighbors allowed (G \ H) i = neighbors allowed G i \ neighbors allowed H i := by
  ext j
  simp only [neighbors, mem_filter, mem_sdiff]
  tauto

omit [Fintype I] in
open Classical in
/-- Removing `H` releases a reserve precisely when all its owner's destinations
in `G` lie in `H`. -/
lemma active_difference (allowed : I → J → Prop) (G H : Finset J) (i : I) :
    (if (neighbors allowed G i).Nonempty then (1 : ℝ) else 0) -
      (if (neighbors allowed (G \ H) i).Nonempty then 1 else 0) =
    if (neighbors allowed G i).Nonempty ∧ neighbors allowed G i ⊆ H
      then 1 else 0 := by
  have hempty : neighbors allowed (G \ H) i = ∅ ↔ neighbors allowed G i ⊆ H := by
    rw [neighbors_sdiff, sdiff_eq_empty_iff_subset]
    simp only [neighbors, subset_iff, mem_filter]
    constructor
    · intro h j hj
      exact (h hj).1
    · intro h j hj
      exact ⟨h hj, hj.2⟩
  have hne : (neighbors allowed (G \ H) i).Nonempty ↔
      ¬ neighbors allowed G i ⊆ H := by
    rw [nonempty_iff_ne_empty, ne_eq, hempty]
  by_cases hG : (neighbors allowed G i).Nonempty
  · simp only [hG, if_true, true_and, hne]
    split_ifs <;> norm_num
  · have hs : neighbors allowed G i ⊆ H := by
      rw [not_nonempty_iff_eq_empty.mp hG]
      exact empty_subset H
    simp [hG, hne, hs]

open Classical in
/-- The exact change in defect when deleting part of a destination set. -/
lemma defect_sub_sdiff (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    {G H : Finset J} (hHG : H ⊆ G) :
    defect allowed r q G - defect allowed r q (G \ H) =
      (∑ i, r i * (neighbors allowed H i).card) +
      (∑ i with (neighbors allowed G i).Nonempty ∧ neighbors allowed G i ⊆ H, r i) -
      q * H.card := by
  have hcard : ((G \ H).card : ℝ) + H.card = G.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hHG
  have hrow (i : I) :
      r i * ((neighbors allowed G i).card +
          if (neighbors allowed G i).Nonempty then (1 : ℝ) else 0) -
        r i * ((neighbors allowed (G \ H) i).card +
          if (neighbors allowed (G \ H) i).Nonempty then 1 else 0) =
      r i * (neighbors allowed H i).card +
        if (neighbors allowed G i).Nonempty ∧ neighbors allowed G i ⊆ H then r i else 0 := by
    have hc : ((neighbors allowed (G \ H) i).card : ℝ) +
        (neighbors allowed H i).card = (neighbors allowed G i).card := by
      rw [neighbors_sdiff]
      exact_mod_cast card_sdiff_add_card_eq_card (neighbors_mono allowed hHG i)
    have ha := active_difference allowed G H i
    rw [← hc]
    split_ifs at * <;> nlinarith
  unfold defect
  rw [sum_filter]
  have hr := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => hrow i)
  rw [sum_sub_distrib, sum_add_distrib] at hr
  rw [← hcard]
  linarith

open Classical in
/-- The inequalities sufficient to transport active reserves after retaining
the baseline payment on each allowed edge. -/
noncomputable def CutInequalities (allowed : I → J → Prop) (r : I → ℝ)
    (q : ℝ) (G : Finset J) : Prop :=
  ∀ H ⊆ G, (∑ i, r i * (neighbors allowed H i).card) +
    (∑ i with (neighbors allowed G i).Nonempty ∧ neighbors allowed G i ⊆ H, r i) ≤
    q * H.card

open Classical in
/-- A negative defect admits a nonempty negative-defect set satisfying all
reserve-transport cuts. -/
theorem exists_negative_defect_cutSet [Fintype J] (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (hneg : defect allowed r q univ < 0) :
    ∃ G : Finset J, G.Nonempty ∧ defect allowed r q G < 0 ∧
      CutInequalities allowed r q G := by
  obtain ⟨G, _, hG⟩ := exists_min_image (univ : Finset (Finset J)) (defect allowed r q)
    univ_nonempty
  have hnegG := (hG univ (mem_univ _)).trans_lt hneg
  refine ⟨G, ?_, hnegG, ?_⟩
  · by_contra hn
    simpa [not_nonempty_iff_eq_empty.mp hn] using hnegG
  · intro H hHG
    have h := hG (G \ H) (mem_univ _)
    have heq := defect_sub_sdiff allowed r q hHG
    linarith

variable [Fintype J]

open Classical in
/-- Keep the reserve-sized baseline on each allowed edge into `G`. -/
noncomputable def baseline (allowed : I → J → Prop) (r : I → ℝ) (G : Finset J)
    (i : I) (j : J) : ℝ :=
  if j ∈ neighbors allowed G i then r i else 0

omit [Fintype I] in
open Classical in
lemma sum_baseline_row (allowed : I → J → Prop) (r : I → ℝ) (G : Finset J) (i : I) :
    ∑ j, baseline allowed r G i j = r i * (neighbors allowed G i).card := by
  simp [baseline, mul_comm]

omit [Fintype J] in
open Classical in
lemma sum_baseline_columns (allowed : I → J → Prop) (r : I → ℝ)
    {G H : Finset J} (hHG : H ⊆ G) :
    ∑ j ∈ H, ∑ i, baseline allowed r G i j =
      ∑ i, r i * (neighbors allowed H i).card := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    ∑ j ∈ H, baseline allowed r G i j =
        ∑ j ∈ H, if allowed i j then r i else 0 := by
      apply sum_congr rfl
      intro j hj
      simp [baseline, neighbors, hHG hj]
    _ = r i * (neighbors allowed H i).card := by
      simp [← sum_filter, neighbors, mul_comm]

open Classical in
/-- A source sends its reserve exactly when it has a destination in `G`. -/
noncomputable def reserveSupply (allowed : I → J → Prop) (r : I → ℝ) (G : Finset J)
    (i : I) : ℝ :=
  if (neighbors allowed G i).Nonempty then r i else 0

open Classical in
/-- Capacities remaining after reserving each edge's baseline payment. -/
noncomputable def remainingCapacity (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (G : Finset J) (j : J) : ℝ :=
  if j ∈ G then q - ∑ i, baseline allowed r G i j else 0

open Classical in
lemma reserve_cutCondition (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (G : Finset J) (hcut : CutInequalities allowed r q G) :
    Transportation.CutCondition (fun i j => j ∈ neighbors allowed G i)
      (reserveSupply allowed r G) (remainingCapacity allowed r q G) := by
  intro S
  have hsub (i : I) : (∀ j, j ∈ neighbors allowed G i → j ∈ S) ↔
      neighbors allowed G i ⊆ S ∩ G := by
    constructor
    · intro h j hj
      exact mem_inter.mpr ⟨h j hj, (mem_filter.mp hj).1⟩
    · intro h j hj
      exact (mem_inter.mp (h hj)).1
  have hleft :
      (∑ i with ∀ j, j ∈ neighbors allowed G i → j ∈ S, reserveSupply allowed r G i) =
      ∑ i with (neighbors allowed G i).Nonempty ∧ neighbors allowed G i ⊆ S ∩ G, r i := by
    simp only [sum_filter, reserveSupply, hsub]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp_all
  have hright : ∑ j ∈ S, remainingCapacity allowed r q G j =
      q * (S ∩ G).card - ∑ i, r i * (neighbors allowed (S ∩ G) i).card := by
    simp only [remainingCapacity, sum_ite_mem, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [sum_baseline_columns allowed r inter_subset_right]
    ring
  simp only [sum_filter] at hleft ⊢
  rw [hleft, hright]
  have h := hcut (S ∩ G) inter_subset_right
  simp only [sum_filter] at h
  linarith

open Classical in
/-- Auxiliary payments keep the baseline, distribute each active reserve, and
respect the capacity of every retained destination. -/
structure IsAuxiliary (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (G : Finset J) (s : I → J → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ s i j
  support : ∀ i j, j ∉ neighbors allowed G i → s i j = 0
  lower : ∀ i j, j ∈ neighbors allowed G i → r i ≤ s i j
  row : ∀ i, ∑ j, s i j = r i * ((neighbors allowed G i).card +
    if (neighbors allowed G i).Nonempty then 1 else 0)
  column : ∀ j, ∑ i, s i j ≤ if j ∈ G then q else 0

open Classical in
/-- The cut inequalities give actual payments, without dividing by reserves. -/
theorem exists_auxiliary_of_cuts (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (G : Finset J) (hr : ∀ i, 0 ≤ r i) (hcut : CutInequalities allowed r q G) :
    ∃ s : I → J → ℝ, IsAuxiliary allowed r q G s := by
  have hrs : ∀ i, 0 ≤ reserveSupply allowed r G i := by
    intro i
    exact ite_nonneg (hr i) le_rfl
  obtain ⟨f, hf, hsupport, hrow, hcolumn⟩ := Transportation.exists_transport
    (fun i j => j ∈ neighbors allowed G i) (reserveSupply allowed r G)
    (remainingCapacity allowed r q G) hrs (reserve_cutCondition allowed r q G hcut)
  refine ⟨fun i j => baseline allowed r G i j + f i j, ?_⟩
  constructor
  · intro i j
    exact add_nonneg (ite_nonneg (hr i) le_rfl) (hf i j)
  · intro i j hij
    simp [baseline, hij, hsupport i j hij]
  · intro i j hij
    simp only [baseline, if_pos hij]
    exact le_add_of_nonneg_right (hf i j)
  · intro i
    rw [sum_add_distrib, sum_baseline_row, hrow]
    unfold reserveSupply
    split_ifs <;> ring
  · intro j
    rw [sum_add_distrib]
    have h := hcolumn j
    by_cases hj : j ∈ G
    · simp only [remainingCapacity, if_pos hj] at h ⊢
      linarith
    · have hb : ∑ i, baseline allowed r G i j = 0 := by
        apply sum_eq_zero
        intro i _
        simp [baseline, neighbors, hj]
      simp only [remainingCapacity, if_neg hj] at h ⊢
      linarith

open Classical in
lemma IsAuxiliary.row_of_active {allowed : I → J → Prop} {r : I → ℝ} {q : ℝ}
    {G : Finset J} {s : I → J → ℝ} (hs : IsAuxiliary allowed r q G s)
    (i : I) (hi : (neighbors allowed G i).Nonempty) :
    ∑ j, s i j = r i * ((neighbors allowed G i).card + 1) := by
  simpa only [if_pos hi] using hs.row i

open Classical in
lemma IsAuxiliary.total {allowed : I → J → Prop} {r : I → ℝ} {q : ℝ}
    {G : Finset J} {s : I → J → ℝ} (hs : IsAuxiliary allowed r q G s) :
    ∑ i, ∑ j, s i j = q * G.card + defect allowed r q G := by
  simp_rw [hs.row]
  unfold defect
  ring


/-- Auxiliary payments use the selected set's capacity less its surplus Γ. -/
lemma IsAuxiliary.total_eq_capacity_sub_surplus {allowed : I → J → Prop} {r : I → ℝ}
    {q : ℝ} {G : Finset J} {s : I → J → ℝ} (hs : IsAuxiliary allowed r q G s) :
    ∑ i, ∑ j, s i j = q * G.card - capacitySurplus allowed r q G := by
  rw [capacitySurplus_eq_neg_defect, sub_neg_eq_add]
  exact hs.total

open Classical in
/-- A negative-defect network has a nonempty family of destinations and an
auxiliary allocation with strictly less total payment than their capacity. -/
theorem exists_auxiliary (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hneg : defect allowed r q univ < 0) :
    ∃ (G : Finset J) (s : I → J → ℝ), G.Nonempty ∧ defect allowed r q G < 0 ∧
      IsAuxiliary allowed r q G s ∧ (∑ i, ∑ j, s i j) < q * G.card := by
  obtain ⟨G, hG, hnegG, hcut⟩ := exists_negative_defect_cutSet allowed r q hneg
  obtain ⟨s, hs⟩ := exists_auxiliary_of_cuts allowed r q G hr hcut
  refine ⟨G, s, hG, hnegG, hs, ?_⟩
  rw [hs.total]
  linarith

end ABCVoting.HarmonicEntropy.Auxiliary
