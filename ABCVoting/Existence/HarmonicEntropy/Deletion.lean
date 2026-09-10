import ABCVoting.Existence.HarmonicEntropy.Payments
import ABCVoting.Existence.HarmonicEntropy.Canonical
import ABCVoting.Existence.HarmonicEntropy.DeleteRow
import ABCVoting.Existence.HarmonicEntropy.Auxiliary
import ABCVoting.Existence.HarmonicEntropy.QuadraticTransport

/-!
# Deleting a candidate at a bounded harmonic entropy cost
-/

namespace ABCVoting.HarmonicEntropy

open Finset BigOperators

namespace Auxiliary

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype J] in
/-- The negative-defect selection can be restricted to a prescribed ambient set. -/
theorem exists_defect_minimizer_cutSet_on (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (U : Finset J) (hneg : defect allowed r q U < 0) :
    ∃ G : Finset J, G ⊆ U ∧ G.Nonempty ∧ defect allowed r q G ≤ defect allowed r q U ∧
      CutInequalities allowed r q G := by
  classical
  obtain ⟨G, hGU, hG⟩ := exists_min_image U.powerset (defect allowed r q)
    ⟨∅, mem_powerset.mpr (empty_subset U)⟩
  have hsub := mem_powerset.mp hGU
  have hnegG := (hG U (by simp)).trans_lt hneg
  refine ⟨G, hsub, ?_, hG U (by simp), ?_⟩
  · by_contra hn
    simpa [not_nonempty_iff_eq_empty.mp hn] using hnegG
  · intro H hHG
    have h := hG (G \ H) (mem_powerset.mpr (sdiff_subset.trans hsub))
    have heq := defect_sub_sdiff allowed r q hHG
    linarith

omit [Fintype J] in
/-- The minimizing set has negative defect whenever the ambient set does. -/
theorem exists_negative_defect_cutSet_on (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (U : Finset J) (hneg : defect allowed r q U < 0) :
    ∃ G : Finset J, G ⊆ U ∧ G.Nonempty ∧ defect allowed r q G < 0 ∧
      CutInequalities allowed r q G := by
  obtain ⟨G, hGU, hG, hmin, hcut⟩ := exists_defect_minimizer_cutSet_on allowed r q U hneg
  exact ⟨G, hGU, hG, hmin.trans_lt hneg, hcut⟩

open Classical in
/-- Restrict quadratic balancing to the selected destinations, then extend the
resulting auxiliary payments by zero. -/
theorem exists_auxiliary_average_slack_max_on (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (U : Finset J) (hr : ∀ i, 0 ≤ r i) (hneg : defect allowed r q U < 0) :
    ∃ (G : Finset J) (s : I → J → ℝ) (c : J),
      G ⊆ U ∧ c ∈ G ∧ IsAuxiliary allowed r q G s ∧
      defect allowed r q G ≤ defect allowed r q U ∧
      (∑ i, s i c) ≤ (q * G.card + defect allowed r q G) / G.card ∧
      (∑ i, s i c) < q ∧
      ∀ i, allowed i c → ∀ d ∈ G, allowed i d → s i d ≤ s i c := by
  obtain ⟨G, hGU, _, hminG, hcut⟩ := exists_defect_minimizer_cutSet_on allowed r q U hneg
  have hnegG := hminG.trans_lt hneg
  obtain ⟨a, ha⟩ := exists_auxiliary_of_cuts allowed r q G hr hcut
  let b : I → ℝ := fun i => r i * ((neighbors allowed G i).card +
    if (neighbors allowed G i).Nonempty then 1 else 0)
  have hrow (i : I) : (∑ d : G, a i d) = b i := by
    calc
      (∑ d : G, a i d) = ∑ d ∈ G, a i d := Finset.sum_coe_sort G (a i)
      _ = ∑ d, a i d := by
        apply sum_subset (subset_univ G)
        intro d _ hd
        apply ha.support i d
        simpa [neighbors, hd]
      _ = b i := ha.row i
  have hstart : Transportation.LowerFeasible (fun i (d : G) => allowed i d) r b q
      (fun i d => a i d) := by
    refine ⟨fun i d => ha.nonneg i d, ?_, ?_, hrow, ?_⟩
    · intro i d hid
      exact ha.support i d (by simp [neighbors, hid])
    · intro i d hid
      exact ha.lower i d (by simp [neighbors, d.property, hid])
    · intro d
      simpa only [if_pos d.property] using ha.column d
  have hmass : (∑ i, b i) = q * G.card + defect allowed r q G := by
    have he := ha.total
    simp_rw [ha.row] at he
    exact he
  have htotal : (∑ i, b i) < (Fintype.card G : ℝ) * q := by
    rw [Fintype.card_coe, hmass]
    linarith
  obtain ⟨t, c, ht, hcavg, hc, hmax⟩ := Transportation.exists_transport_average_slack_max
    (fun i (d : G) => allowed i d) r b q ⟨_, hstart⟩ htotal
  let s : I → J → ℝ := fun i d => if hd : d ∈ G then t i ⟨d, hd⟩ else 0
  have hs_mem (i : I) (d : G) : s i d = t i d := by simp [s]
  have hs_sum (i : I) : ∑ d, s i d = ∑ d : G, t i d := by
    calc
      ∑ d, s i d = ∑ d ∈ G, s i d := by
        symm
        apply sum_subset (subset_univ G)
        intro d _ hd
        simp [s, hd]
      _ = ∑ d : G, t i d := by
        rw [← Finset.sum_coe_sort G (s i)]
        exact sum_congr rfl (fun d _ => hs_mem i d)
  refine ⟨G, s, c, hGU, c.property, ?_, hminG, ?_, ?_, ?_⟩
  · constructor
    · intro i d
      dsimp [s]
      split_ifs with hd
      · exact ht.1 i ⟨d, hd⟩
      · exact le_rfl
    · intro i d hid
      by_cases hd : d ∈ G
      · have hn : ¬allowed i d := by simpa [neighbors, hd] using hid
        simpa [s, hd] using ht.2.1 i ⟨d, hd⟩ hn
      · simp [s, hd]
    · intro i d hid
      have hd := (mem_filter.mp hid).1
      have had := (mem_filter.mp hid).2
      simpa [s, hd] using ht.2.2.1 i ⟨d, hd⟩ had
    · intro i
      rw [hs_sum]
      exact ht.2.2.2.1 i
    · intro d
      by_cases hd : d ∈ G
      · simpa [s, hd] using ht.2.2.2.2 ⟨d, hd⟩
      · simp [s, hd]
  · simpa only [hs_mem, Fintype.card_coe, hmass] using hcavg
  · simpa only [hs_mem] using hc
  · intro i hic d hd hid
    simpa [s, hd, c.property] using hmax i hic ⟨d, hd⟩ hid

open Classical in
/-- The average-load conclusion in particular gives a slack removable column. -/
theorem exists_auxiliary_slack_max_on (allowed : I → J → Prop) (r : I → ℝ) (q : ℝ)
    (U : Finset J) (hr : ∀ i, 0 ≤ r i) (hneg : defect allowed r q U < 0) :
    ∃ (G : Finset J) (s : I → J → ℝ) (c : J),
      G ⊆ U ∧ c ∈ G ∧ IsAuxiliary allowed r q G s ∧
      (∑ i, s i c) < q ∧
      ∀ i, allowed i c → ∀ d ∈ G, allowed i d → s i d ≤ s i c := by
  obtain ⟨G, s, c, hGU, hcG, hs, _, _, hc, hmax⟩ :=
    exists_auxiliary_average_slack_max_on allowed r q U hr hneg
  exact ⟨G, s, c, hGU, hcG, hs, hc, hmax⟩

end Auxiliary

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-- The unsaturated set retains the committee's entire budget-capacity gap. -/
lemma defect_le_of_saturated_complement (inst : ABCInstance V C k)
    (W U : Finset C) (q : ℝ) {x : Allocation V C} (hx : Feasible inst W q x)
    (hUW : U ⊆ W)
    (hpay : ∀ c ∈ U, ∀ i, c ∈ inst.approves i → x i (some c) = x i none)
    (hsat : ∀ c ∈ W \ U, (∑ i, x i (some c)) = q) :
    Auxiliary.defect (fun i c => c ∈ inst.approves i) (fun i => x i none) q U ≤
      (Fintype.card V : ℝ) - W.card * q := by
  classical
  have hbudget (i : V) : x i none + ∑ c ∈ W, x i (some c) = 1 := by
    have hs : (∑ c ∈ W, x i (some c)) = ∑ c, x i (some c) := by
      apply sum_subset (subset_univ W)
      intro c _ hc
      exact hx.2.1 i c (Or.inl hc)
    rw [hs]
    simpa only [Fintype.sum_option] using (hx.1 i).2
  have hUrow (i : V) :
      ∑ c ∈ U, x i (some c) =
        x i none * (Auxiliary.neighbors (fun i c => c ∈ inst.approves i) U i).card := by
    calc
      ∑ c ∈ U, x i (some c) =
          ∑ c ∈ U, if c ∈ inst.approves i then x i none else 0 := by
        apply sum_congr rfl
        intro c hc
        by_cases hic : c ∈ inst.approves i
        · simp [hic, hpay c hc i hic]
        · simp [hic, hx.2.1 i c (Or.inr hic)]
      _ = _ := by
        have hn : Auxiliary.neighbors (fun i c => c ∈ inst.approves i) U i =
            U ∩ inst.approves i := by ext c; simp [Auxiliary.neighbors]
        simp [hn, mul_comm]
  have htotal :
      (∑ i, (x i none + ∑ c ∈ U, x i (some c))) +
        (∑ c ∈ W \ U, ∑ i, x i (some c)) = Fintype.card V := by
    calc
      _ = ∑ i, ((x i none + ∑ c ∈ U, x i (some c)) +
          ∑ c ∈ W \ U, x i (some c)) := by rw [sum_comm]; simp only [sum_add_distrib]
      _ = ∑ _i : V, (1 : ℝ) := by
        apply sum_congr rfl
        intro i _
        have h := sum_sdiff (f := fun c => x i (some c)) hUW
        linarith [hbudget i]
      _ = _ := by simp
  have hcols : (∑ c ∈ W \ U, ∑ i, x i (some c)) = q * (W \ U).card := by
    calc
      _ = ∑ _c ∈ W \ U, q := sum_congr rfl hsat
      _ = _ := by simp [mul_comm]
  have hbound :
      (∑ i, x i none * ((Auxiliary.neighbors (fun i c => c ∈ inst.approves i) U i).card +
        if (Auxiliary.neighbors (fun i c => c ∈ inst.approves i) U i).Nonempty then 1 else 0)) ≤
      ∑ i, (x i none + ∑ c ∈ U, x i (some c)) := by
    apply sum_le_sum
    intro i _
    rw [hUrow]
    split_ifs <;> nlinarith [hx.nonneg i none]
  have hcard : ((W \ U).card : ℝ) + U.card = W.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hUW
  rw [hcols] at htotal
  unfold Auxiliary.defect
  nlinarith [congrArg (fun z : ℝ => q * z) hcard]

/-- In the paper's sign convention, the capacity surplus retains the full gap. -/
lemma capacitySurplus_ge_of_saturated_complement (inst : ABCInstance V C k)
    (W U : Finset C) (q : ℝ) {x : Allocation V C} (hx : Feasible inst W q x)
    (hUW : U ⊆ W)
    (hpay : ∀ c ∈ U, ∀ i, c ∈ inst.approves i → x i (some c) = x i none)
    (hsat : ∀ c ∈ W \ U, (∑ i, x i (some c)) = q) :
    (W.card : ℝ) * q - Fintype.card V ≤
      Auxiliary.capacitySurplus (fun i c => c ∈ inst.approves i) (fun i => x i none) q U := by
  rw [Auxiliary.capacitySurplus_eq_neg_defect]
  have h := defect_le_of_saturated_complement inst W U q hx hUW hpay hsat
  linarith

/-- In particular, excess total capacity gives a negative defect. -/
lemma negative_defect_of_saturated_complement (inst : ABCInstance V C k)
    (W U : Finset C) (q : ℝ) {x : Allocation V C} (hx : Feasible inst W q x)
    (hUW : U ⊆ W)
    (hpay : ∀ c ∈ U, ∀ i, c ∈ inst.approves i → x i (some c) = x i none)
    (hsat : ∀ c ∈ W \ U, (∑ i, x i (some c)) = q)
    (hlarge : (Fintype.card V : ℝ) < W.card * q) :
    Auxiliary.defect (fun i c => c ∈ inst.approves i) (fun i => x i none) q U < 0 := by
  have h := defect_le_of_saturated_complement inst W U q hx hUW hpay hsat
  linarith

/-- Column capacities and support survive the rowwise deletion transformation. -/
lemma feasible_deletion_of_rows (inst : ABCInstance V C k) (W G : Finset C) (q : ℝ)
    {x y : Allocation V C} {s : V → C → ℝ} (hx : Feasible inst W q x)
    (hs : Auxiliary.IsAuxiliary (fun i d => d ∈ inst.approves i)
      (fun i => x i none) q G s)
    (hGW : G ⊆ W) (c : C) (hcG : c ∈ G)
    (hpay : ∀ d ∈ G, ∀ i, d ∈ inst.approves i → x i (some d) = x i none)
    (hyprob : ∀ i, IsProbabilityVector (y i))
    (hy : ∀ i d, y i (some d) =
      if c ∈ inst.approves i then
        if d = c then 0
        else if d ∈ Auxiliary.neighbors (fun i d => d ∈ inst.approves i) G i
          then s i d else x i (some d)
      else x i (some d)) :
    Feasible inst (W.erase c) q y := by
  classical
  refine ⟨hyprob, ?_, ?_⟩
  · intro i d hd
    rw [hy]
    by_cases hic : c ∈ inst.approves i
    · simp only [if_pos hic]
      by_cases hdc : d = c
      · simp [hdc]
      · simp only [if_neg hdc]
        have hbad : d ∉ W ∨ d ∉ inst.approves i := by
          rcases hd with hd | hd
          · exact Or.inl (fun hdW => hd (mem_erase.mpr ⟨hdc, hdW⟩))
          · exact Or.inr hd
        have hn : d ∉ Auxiliary.neighbors (fun i d => d ∈ inst.approves i) G i := by
          intro hn
          have hn' : d ∈ G ∧ d ∈ inst.approves i := by
            simpa only [Auxiliary.neighbors, mem_filter] using hn
          exact hbad.elim (fun h => h (hGW hn'.1)) (fun h => h hn'.2)
        simp [hn, hx.2.1 i d hbad]
    · simp only [if_neg hic]
      apply hx.2.1 i d
      rcases hd with hd | hd
      · by_cases hdc : d = c
        · subst d; exact Or.inr hic
        · exact Or.inl (fun hdW => hd (mem_erase.mpr ⟨hdc, hdW⟩))
      · exact Or.inr hd
  · intro d
    by_cases hdG : d ∈ G
    · have hpoint (i : V) : y i (some d) ≤ s i d := by
        rw [hy]
        by_cases hic : c ∈ inst.approves i
        · simp only [if_pos hic]
          by_cases hdc : d = c
          · simp only [if_pos hdc]
            exact hs.nonneg i d
          · simp only [if_neg hdc]
            by_cases hid : d ∈ inst.approves i
            · simp [Auxiliary.neighbors, hdG, hid]
            · simp [Auxiliary.neighbors, hid, hx.2.1 i d (Or.inr hid), hs.nonneg i d]
        · simp only [if_neg hic]
          by_cases hid : d ∈ inst.approves i
          · rw [hpay d hdG i hid]
            exact hs.lower i d (by simp [Auxiliary.neighbors, hdG, hid])
          · rw [hx.2.1 i d (Or.inr hid)]
            exact hs.nonneg i d
      exact (sum_le_sum (fun i _ => hpoint i)).trans
        (by simpa only [if_pos hdG] using hs.column d)
    · have hpoint (i : V) : y i (some d) = x i (some d) := by
        rw [hy]
        have hdc : d ≠ c := by intro he; subst d; exact hdG hcG
        simp [hdc, Auxiliary.neighbors, hdG]
      simpa only [hpoint] using hx.2.2 d

/-- A feasible rowwise deletion loses at most its auxiliary column load. -/
lemma committeeValue_deletion_le_auxiliary_column (inst : ABCInstance V C k)
    (W G : Finset C) {q : ℝ} (hq : 0 ≤ q)
    {x y : Allocation V C} {s : V → C → ℝ} (hx : Feasible inst W q x)
    (hopt : IsMaxOn allocationEntropy {z | Feasible inst W q z} x)
    (hs : Auxiliary.IsAuxiliary (fun i d => d ∈ inst.approves i)
      (fun i => x i none) q G s)
    (hGW : G ⊆ W) (c : C) (hcG : c ∈ G)
    (hpay : ∀ d ∈ G, ∀ i, d ∈ inst.approves i → x i (some d) = x i none)
    (hyprob : ∀ i, IsProbabilityVector (y i))
    (hy : ∀ i d, y i (some d) =
      if c ∈ inst.approves i then
        if d = c then 0
        else if d ∈ Auxiliary.neighbors (fun i d => d ∈ inst.approves i) G i
          then s i d else x i (some d)
      else x i (some d))
    (hyloss : ∀ i, harmonicEntropy (x i) - harmonicEntropy (y i) = s i c) :
    committeeValue inst W q - committeeValue inst (W.erase c) q ≤ ∑ i, s i c := by
  have hyfeas := feasible_deletion_of_rows inst W G q hx hs hGW c hcG hpay hyprob hy
  have hle := allocationEntropy_le_committeeValue inst (W.erase c) hq hyfeas
  rw [committeeValue_eq_of_optimal inst W q hx hopt]
  have hloss : allocationEntropy x - allocationEntropy y = ∑ i, s i c := by
    simp only [allocationEntropy, ← sum_sub_distrib, hyloss]
  linarith

/-- A feasible rowwise deletion whose total loss is the slack auxiliary column
gives the required committee-value bound. -/
lemma committeeValue_deletion_of_auxiliary_rows (inst : ABCInstance V C k)
    (W G : Finset C) {q : ℝ} (hq : 0 ≤ q)
    {x y : Allocation V C} {s : V → C → ℝ} (hx : Feasible inst W q x)
    (hopt : IsMaxOn allocationEntropy {z | Feasible inst W q z} x)
    (hs : Auxiliary.IsAuxiliary (fun i d => d ∈ inst.approves i)
      (fun i => x i none) q G s)
    (hGW : G ⊆ W) (c : C) (hcG : c ∈ G) (hslack : (∑ i, s i c) < q)
    (hpay : ∀ d ∈ G, ∀ i, d ∈ inst.approves i → x i (some d) = x i none)
    (hyprob : ∀ i, IsProbabilityVector (y i))
    (hy : ∀ i d, y i (some d) =
      if c ∈ inst.approves i then
        if d = c then 0
        else if d ∈ Auxiliary.neighbors (fun i d => d ∈ inst.approves i) G i
          then s i d else x i (some d)
      else x i (some d))
    (hyloss : ∀ i, harmonicEntropy (x i) - harmonicEntropy (y i) = s i c) :
    committeeValue inst W q - committeeValue inst (W.erase c) q < q := by
  exact (committeeValue_deletion_le_auxiliary_column inst W G hq hx hopt hs hGW c hcG
    hpay hyprob hy hyloss).trans_lt hslack

/-- If a committee's total capacity exceeds the electorate's budget, some
candidate can be deleted at an entropy loss no greater than the average voter
budget per committee member. -/
theorem committeeValue_deletion_le_average (inst : ABCInstance V C k) (W : Finset C)
    {q : ℝ} (hq : 0 < q)
    (hcapacity : (Fintype.card V : ℝ) < (W.card : ℝ) * q) :
    ∃ c ∈ W, committeeValue inst W q - committeeValue inst (W.erase c) q ≤
      (Fintype.card V : ℝ) / W.card := by
  classical
  obtain ⟨x, hx, hopt, hle, hequal⟩ := exists_canonical_optimal inst W hq.le
  let U := W.filter (fun c => (∑ i, x i (some c)) < q)
  have hUW : U ⊆ W := filter_subset _ _
  have hpayU : ∀ c ∈ U, ∀ i, c ∈ inst.approves i → x i (some c) = x i none := by
    intro c hc
    have hc' := mem_filter.mp hc
    exact hequal c hc'.1 hc'.2
  have hsat : ∀ c ∈ W \ U, (∑ i, x i (some c)) = q := by
    intro c hc
    have hW := (mem_sdiff.mp hc).1
    have hn := (mem_sdiff.mp hc).2
    have hge : q ≤ ∑ i, x i (some c) := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hW, lt_of_not_ge h⟩)
    exact le_antisymm (hx.2.2 c) hge
  have hdefect := defect_le_of_saturated_complement inst W U q hx hUW hpayU hsat
  have hneg : Auxiliary.defect (fun i d => d ∈ inst.approves i)
      (fun i => x i none) q U < 0 := by linarith
  obtain ⟨G, s, c, hGU, hcG, hs, hminG, havg, _, hmax⟩ :=
    Auxiliary.exists_auxiliary_average_slack_max_on
    (fun i d => d ∈ inst.approves i) (fun i => x i none) q U
    (fun i => hx.nonneg i none) hneg
  have hGW : G ⊆ W := hGU.trans hUW
  have hWpos : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr ⟨c, hGW hcG⟩
  have hGpos : (0 : ℝ) < G.card := by exact_mod_cast card_pos.mpr ⟨c, hcG⟩
  have hGleW : (G.card : ℝ) ≤ W.card := by exact_mod_cast card_le_card hGW
  have havgW : (Fintype.card V : ℝ) / W.card < q := by
    apply (div_lt_iff₀ hWpos).mpr
    simpa only [mul_comm] using hcapacity
  have hdefectG := hminG.trans hdefect
  have hmulavg := div_mul_cancel₀ (Fintype.card V : ℝ) hWpos.ne'
  have hgap : 0 ≤ ((W.card : ℝ) - G.card) *
      (q - (Fintype.card V : ℝ) / W.card) :=
    mul_nonneg (sub_nonneg.mpr hGleW) (sub_nonneg.mpr havgW.le)
  have hmassG : q * G.card +
      Auxiliary.defect (fun i d => d ∈ inst.approves i) (fun i => x i none) q G ≤
      ((Fintype.card V : ℝ) / W.card) * G.card := by
    nlinarith
  have hcolumn : (∑ i, s i c) ≤ (Fintype.card V : ℝ) / W.card :=
    havg.trans ((div_le_iff₀ hGpos).mpr hmassG)
  have hpayG : ∀ d ∈ G, ∀ i, d ∈ inst.approves i → x i (some d) = x i none :=
    fun d hd => hpayU d (hGU hd)
  let T (i : V) := Auxiliary.neighbors (fun i d => d ∈ inst.approves i) G i
  have hTmem (i : V) (d : C) : d ∈ T i ↔ d ∈ G ∧ d ∈ inst.approves i := by
    simp only [T, Auxiliary.neighbors, mem_filter]
  have hlocal (i : V) (hic : c ∈ inst.approves i) :
      IsProbabilityVector (deleteRow (x i) (T i) c (s i)) ∧
      harmonicEntropy (x i) - harmonicEntropy (deleteRow (x i) (T i) c (s i)) = s i c := by
    have hcT := (hTmem i c).mpr ⟨hcG, hic⟩
    refine deleteRow_probability_and_loss (hx.1 i) hcT ?_ ?_
      (hs.nonneg i) (hs.support i) (hs.lower i) ?_ ?_
    · intro a
      cases a with
      | none => exact le_rfl
      | some d => exact hle i d
    · intro d hd
      have hd' := (hTmem i d).mp hd
      exact hpayG d hd'.1 i hd'.2
    · exact hs.row_of_active i ⟨c, hcT⟩
    · intro d hd
      have hd' := (hTmem i d).mp hd
      exact hmax i hic d hd'.1 hd'.2
  let y : Allocation V C := fun i =>
    if c ∈ inst.approves i then deleteRow (x i) (T i) c (s i) else x i
  have hyprob (i : V) : IsProbabilityVector (y i) := by
    by_cases hic : c ∈ inst.approves i
    · simpa [y, hic] using (hlocal i hic).1
    · simpa [y, hic] using hx.1 i
  have hy (i : V) (d : C) : y i (some d) =
      if c ∈ inst.approves i then
        if d = c then 0
        else if d ∈ Auxiliary.neighbors (fun i d => d ∈ inst.approves i) G i
          then s i d else x i (some d)
      else x i (some d) := by
    by_cases hic : c ∈ inst.approves i <;> simp [y, hic, deleteRow, T]
  have hyloss (i : V) : harmonicEntropy (x i) - harmonicEntropy (y i) = s i c := by
    by_cases hic : c ∈ inst.approves i
    · simpa [y, hic] using (hlocal i hic).2
    · have hzero := hs.support i c (by simp [Auxiliary.neighbors, hic])
      simp [y, hic, hzero]
  refine ⟨c, hGW hcG, ?_⟩
  exact (committeeValue_deletion_le_auxiliary_column inst W G hq.le hx hopt hs hGW c hcG
    hpayG hyprob hy hyloss).trans hcolumn


/-- The quantitative deletion bound is strictly below the quota whenever total
committee capacity exceeds the electorate's budget. -/
theorem committeeValue_deletion_bound (inst : ABCInstance V C k) (W : Finset C)
    {q : ℝ} (hq : 0 < q)
    (hcapacity : (Fintype.card V : ℝ) < (W.card : ℝ) * q) :
    ∃ c ∈ W, committeeValue inst W q - committeeValue inst (W.erase c) q < q := by
  obtain ⟨c, hc, hbound⟩ := committeeValue_deletion_le_average inst W hq hcapacity
  have hWpos : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr ⟨c, hc⟩
  have havg : (Fintype.card V : ℝ) / W.card < q := by
    apply (div_lt_iff₀ hWpos).mpr
    simpa only [mul_comm] using hcapacity
  exact ⟨c, hc, hbound.trans_lt havg⟩

end ABCVoting.HarmonicEntropy
