import ABCVoting.Axioms.Core
import Mathlib.Data.Real.Basic

/-!
# A reserve certificate for core membership

These certificates imply ordinary integral core membership directly. No
fractional stability or priceability notions are needed.
-/

open Finset BigOperators

namespace ABCInstance

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-- Reserves and supported payments whose candidate totals are bounded by q. -/
structure ReserveCertificate (inst : ABCInstance V C k) (W : Finset C) (q : ℝ)
    (r : V → ℝ) (p : V → C → ℝ) : Prop where
  reserve_nonneg : ∀ i, 0 ≤ r i
  payment_nonneg : ∀ i c, 0 ≤ p i c
  payment_eq_zero : ∀ i c, c ∉ W ∨ c ∉ inst.approves i → p i c = 0
  budget : ∀ i, r i + ∑ c, p i c = 1
  payment_le_reserve : ∀ i c, c ∈ W → c ∈ inst.approves i → p i c ≤ r i
  selected_capacity : ∀ c ∈ W, ∑ i, p i c ≤ q
  unselected_capacity : ∀ c ∉ W, ∑ i ∈ inst.supporters c, r i ≤ q

private lemma charge_ge_one {A W T : Finset C} (r : ℝ) (p : C → ℝ)
    (hr : 0 ≤ r) (hp : ∀ c, 0 ≤ p c)
    (hz : ∀ c, c ∉ W ∨ c ∉ A → p c = 0)
    (hb : r + ∑ c, p c = 1)
    (hle : ∀ c ∈ W, c ∈ A → p c ≤ r)
    (hbetter : (W ∩ A).card < (T ∩ A).card) :
    1 ≤ ∑ c ∈ T, if c ∈ W then p c else if c ∈ A then r else 0 := by
  classical
  let X := W ∩ A
  let Y := T ∩ A
  have hmass : ∑ c ∈ X, p c = ∑ c, p c := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    exact hz c (by simp only [X, Finset.mem_inter] at hc; tauto)
  have hcounts : (X \ Y).card + 1 ≤ (Y \ X).card := by
    have hx := Finset.card_sdiff_add_card_inter X Y
    have hy := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm Y X] at hy
    change X.card < Y.card at hbetter
    omega
  have hlost : ∑ c ∈ X \ Y, p c ≤ ((X \ Y).card : ℝ) * r := by
    calc
      _ ≤ ∑ _c ∈ X \ Y, r := Finset.sum_le_sum (fun c hc =>
        hle c (Finset.mem_inter.mp (Finset.mem_sdiff.mp hc).1).1
          (Finset.mem_inter.mp (Finset.mem_sdiff.mp hc).1).2)
      _ = _ := by simp
  have hgain : ∑ c ∈ Y \ X,
      (if c ∈ W then p c else if c ∈ A then r else 0) = ((Y \ X).card : ℝ) * r := by
    calc
      _ = ∑ _c ∈ Y \ X, r := by
        apply Finset.sum_congr rfl
        intro c hc
        have hca : c ∈ A := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hc).1).2
        have hcw : c ∉ W := by
          intro hcW
          exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_inter.mpr ⟨hcW, hca⟩)
        simp [hcw, hca]
      _ = _ := by simp
  have hcommon : ∑ c ∈ Y ∩ X,
      (if c ∈ W then p c else if c ∈ A then r else 0) = ∑ c ∈ X ∩ Y, p c := by
    rw [Finset.inter_comm Y X]
    apply Finset.sum_congr rfl
    intro c hc
    have hcw : c ∈ W := (Finset.mem_inter.mp (Finset.mem_inter.mp hc).1).1
    simp [hcw]
  have hsplit : (∑ c ∈ X \ Y, p c) + ∑ c ∈ X ∩ Y, p c = ∑ c ∈ X, p c := by
    simpa only [Finset.sdiff_inter_self_left] using
      (Finset.sum_sdiff (f := p) (Finset.inter_subset_left : X ∩ Y ⊆ X))
  have hcharge : (∑ c ∈ Y \ X, if c ∈ W then p c else if c ∈ A then r else 0) +
      ∑ c ∈ Y ∩ X, (if c ∈ W then p c else if c ∈ A then r else 0) =
      ∑ c ∈ Y, if c ∈ W then p c else if c ∈ A then r else 0 := by
    simpa only [Finset.sdiff_inter_self_left] using
      (Finset.sum_sdiff (f := fun c => if c ∈ W then p c else if c ∈ A then r else 0)
        (Finset.inter_subset_left : Y ∩ X ⊆ Y))
  rw [hgain, hcommon] at hcharge
  have hcountsr : ((X \ Y).card : ℝ) + 1 ≤ ((Y \ X).card : ℝ) := by
    exact_mod_cast hcounts
  have hprod := mul_le_mul_of_nonneg_right hcountsr hr
  have hy : 1 ≤ ∑ c ∈ Y, if c ∈ W then p c else if c ∈ A then r else 0 := by
    rw [← hmass] at hb
    linarith
  apply hy.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_left)
  intro c _ _
  split_ifs
  · exact hp c
  · exact hr
  · exact le_rfl

/-- A certificate at or below the Hare quota still implies core membership
when every unelected candidate has a strict bound on its supporters' reserves.
Every improving alternative contains an unelected candidate, which makes the
coalition's total charge strictly smaller than its affordable budget. -/
theorem is_in_core_of_reserve_certificate_of_strict_reserves [Nonempty V]
    (inst : ABCInstance V C k) (W : Finset C) (q : ℝ) (r : V → ℝ) (p : V → C → ℝ)
    (h : inst.ReserveCertificate W q r p)
    (hq : q ≤ (Fintype.card V : ℝ) / k)
    (hstrict : ∀ c ∉ W, ∑ i ∈ inst.supporters c, r i < q) :
    inst.is_in_core W := by
  classical
  intro S T l hl hST
  by_contra hnot
  have hbetter : ∀ i ∈ S, (W ∩ inst.approves i).card < (T ∩ inst.approves i).card := by
    simpa only [not_exists, not_and, not_le] using hnot
  have hS : S.Nonempty := inst.l_large_nonempty S l hl Fintype.card_pos hST.1
  obtain ⟨i, hi⟩ := hS
  have houtside : ∃ d ∈ T, d ∉ W := by
    by_contra hn
    have hTW : T ⊆ W := by
      intro d hd
      by_contra hdW
      exact hn ⟨d, hd, hdW⟩
    have hutil : (T ∩ inst.approves i).card ≤ (W ∩ inst.approves i).card := by
      apply card_le_card
      intro c hc
      exact mem_inter.mpr ⟨hTW (mem_inter.mp hc).1, (mem_inter.mp hc).2⟩
    exact (not_lt_of_ge hutil) (hbetter i hi)
  obtain ⟨d, hdT, hdW⟩ := houtside
  let charge (i : V) (c : C) : ℝ :=
    if c ∈ W then p i c else if c ∈ inst.approves i then r i else 0
  have hc_nonneg : ∀ i c, 0 ≤ charge i c := by
    intro i c
    dsimp [charge]
    split_ifs
    · exact h.payment_nonneg i c
    · exact h.reserve_nonneg i
    · exact le_rfl
  have hrow : ∀ i ∈ S, 1 ≤ ∑ c ∈ T, charge i c := by
    intro i hi
    exact charge_ge_one (r i) (p i) (h.reserve_nonneg i) (h.payment_nonneg i)
      (h.payment_eq_zero i) (h.budget i) (h.payment_le_reserve i) (hbetter i hi)
  have hcol : ∀ c, ∑ i, charge i c ≤ q := by
    intro c
    by_cases hc : c ∈ W
    · simpa [charge, hc] using h.selected_capacity c hc
    · simpa [charge, hc, supporters, voters, sum_filter] using
        h.unselected_capacity c hc
  have hdcol : ∑ i, charge i d < q := by
    simpa [charge, hdW, supporters, voters, sum_filter] using hstrict d hdW
  have htotal : (S.card : ℝ) < (T.card : ℝ) * q := by
    calc
      (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ S, ∑ c ∈ T, charge i c := sum_le_sum hrow
      _ = ∑ c ∈ T, ∑ i ∈ S, charge i c := sum_comm
      _ ≤ ∑ c ∈ T, ∑ i, charge i c := sum_le_sum (fun c _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hc_nonneg i c))
      _ < ∑ _c ∈ T, q := sum_lt_sum (fun c _ => hcol c) ⟨d, hdT, hdcol⟩
      _ = (T.card : ℝ) * q := by simp
  have hk : (0 : ℝ) < k := by exact_mod_cast inst.k_pos
  have hn : (0 : ℝ) ≤ Fintype.card V := by positivity
  have hTl : (T.card : ℝ) ≤ l := by exact_mod_cast hST.2
  have hlarge : (l : ℝ) * Fintype.card V ≤ S.card * k := by exact_mod_cast hST.1
  have haffordable : (T.card : ℝ) * ((Fintype.card V : ℝ) / k) ≤ S.card := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hk).mpr ((mul_le_mul_of_nonneg_right hTl hn).trans hlarge)
  have hbudget := (mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ T.card)).trans
    haffordable
  exact (not_lt_of_ge hbudget) htotal

end ABCInstance
