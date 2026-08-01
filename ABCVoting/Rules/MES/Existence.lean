/-
# MES Witness Existence

This file proves that every instance admits an MES execution witness
(`MESWitness`), so `is_mes_outcome` is never vacuous and
`mes_satisfies_ejr` yields an unconditional EJR existence theorem.

## Main results

* `exists_waterfill_rho`: the water-filling lemma — a pot of nonnegative
  budgets covering a positive price admits a payment level ρ with
  `∑ min ρ (b i) = price` and some contributor paying the full level.
* `exists_mes_witness` / `exists_mes_outcome`: MES executions always exist.
* `MESWitness.num_rounds_le`: an MES execution has at most k rounds
  (each round extracts exactly `price = n/k` from a total budget of n).
* `exists_ejr_committee`: every instance has a committee of size exactly k
  satisfying EJR (an MES outcome padded with arbitrary candidates).
-/

import ABCVoting.Rules.MES.EJR

open Finset BigOperators

namespace ABCInstance

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

-- ============================================================================
-- 1. PRICE POSITIVITY AND THE WATER-FILLING LEMMA
-- ============================================================================

lemma price_pos [Nonempty V] (inst : ABCInstance V C k) : 0 < inst.price := by
  unfold price
  apply div_pos
  · exact_mod_cast Finset.card_pos.mpr inst.voters_nonempty
  · exact_mod_cast inst.k_pos

omit [Fintype V] in
/--
**Water-filling lemma.** If a finite pot of nonnegative budgets can cover a
positive price `p`, then there is a payment level `ρ ≥ 0` at which charging
every contributor `min ρ (b i)` raises exactly `p`, and at least one
contributor is charged the full level (`ρ ≤ b i`).

The proof peels off minimal contributors: either everyone can pay `p/|N|`
uniformly, or the minimum-budget contributor pays their full budget and we
recurse on the rest.
-/
lemma exists_waterfill_rho : ∀ (n : ℕ) (N : Finset V) (b : V → ℚ) (p : ℚ),
    N.card ≤ n → (∀ i ∈ N, 0 ≤ b i) → 0 < p → p ≤ ∑ i ∈ N, b i →
    ∃ ρ : ℚ, 0 ≤ ρ ∧ (∑ i ∈ N, min ρ (b i)) = p ∧ ∃ i ∈ N, ρ ≤ b i := by
  intro n
  induction n with
  | zero =>
    intro N b p hcard hb hp hple
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at hple
    simp only [Finset.sum_empty] at hple
    linarith
  | succ n ih =>
    intro N b p hcard hb hp hple
    have hNne : N.Nonempty := by
      rcases Finset.eq_empty_or_nonempty N with h | h
      · rw [h] at hple
        simp only [Finset.sum_empty] at hple
        linarith
      · exact h
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image N b hNne
    have hm0 : 0 ≤ b i₀ := hb i₀ hi₀
    have hcard_pos : 0 < N.card := Finset.card_pos.mpr hNne
    have hcardQ : (0 : ℚ) < N.card := by exact_mod_cast hcard_pos
    by_cases hcase : p ≤ N.card * b i₀
    · -- uniform payment ρ = p / |N|
      have hρm : p / N.card ≤ b i₀ := by
        rw [div_le_iff₀ hcardQ]
        linarith [hcase]
      refine ⟨p / N.card, by positivity, ?_, i₀, hi₀, hρm⟩
      have hall : ∀ i ∈ N, min (p / N.card) (b i) = p / N.card := fun i hi =>
        min_eq_left (hρm.trans (hmin i hi))
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
      field_simp
    · -- the minimum-budget contributor pays in full; recurse on the rest
      push Not at hcase
      have hcard' : (N.erase i₀).card ≤ n := by
        have := Finset.card_erase_of_mem hi₀
        omega
      have hsum' : ∑ i ∈ N.erase i₀, b i + b i₀ = ∑ i ∈ N, b i :=
        Finset.sum_erase_add N b hi₀
      have hcard1 : (1 : ℚ) ≤ N.card := by exact_mod_cast hcard_pos
      have hp' : 0 < p - b i₀ := by nlinarith
      have hple' : p - b i₀ ≤ ∑ i ∈ N.erase i₀, b i := by linarith
      obtain ⟨ρ, hρ0, hρsum, i₁, hi₁, hρle⟩ :=
        ih (N.erase i₀) b (p - b i₀) hcard'
          (fun i hi => hb i (Finset.mem_of_mem_erase hi)) hp' hple'
      have hcard_erase : ((N.erase i₀).card : ℚ) = (N.card : ℚ) - 1 := by
        rw [Finset.card_erase_of_mem hi₀, Nat.cast_sub hcard_pos]
        simp
      -- the recursion level is at least the removed minimum
      have hmρ : b i₀ ≤ ρ := by
        by_contra hlt
        push Not at hlt
        have hall : ∀ i ∈ N.erase i₀, min ρ (b i) = ρ := fun i hi =>
          min_eq_left (le_of_lt (lt_of_lt_of_le hlt
            (hmin i (Finset.mem_of_mem_erase hi))))
        rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul] at hρsum
        have hc'0 : (0 : ℚ) ≤ ((N.erase i₀).card : ℚ) := by positivity
        nlinarith [hρsum, hcase, hρ0, hlt, hm0, hp', hcard_erase, hc'0]
      refine ⟨ρ, hρ0, ?_, i₁, Finset.mem_of_mem_erase hi₁, hρle⟩
      have hsplit : ∑ i ∈ N, min ρ (b i) =
          ∑ i ∈ N.erase i₀, min ρ (b i) + min ρ (b i₀) :=
        (Finset.sum_erase_add N _ hi₀).symm
      rw [hsplit, hρsum, min_eq_right hmρ]
      ring

-- ============================================================================
-- 2. CONSTRUCTING THE ρ-FUNCTION AND A SINGLE ROUND
-- ============================================================================

/--
Given nonnegative budgets, there is a ρ-value assignment for all candidates
satisfying the constraints of an `MESRound`.
-/
lemma exists_rho_function [Nonempty V] (inst : ABCInstance V C k) (b : V → ℚ)
    (hb : ∀ i, 0 ≤ b i) :
    ∃ rho : C → RhoValue,
      (∀ c, (rho c = ⊤ ↔ inst.supporter_budget b c < inst.price)) ∧
      (∀ c (ρc : ℚ), rho c = ↑ρc →
        (∑ i ∈ inst.supporters c, min ρc (b i) = inst.price) ∧
        (∃ i ∈ inst.supporters c, ρc ≤ b i) ∧ 0 ≤ ρc) := by
  have H : ∀ c : C, ∃ r : RhoValue,
      (r = ⊤ ↔ inst.supporter_budget b c < inst.price) ∧
      (∀ ρc : ℚ, r = ↑ρc →
        (∑ i ∈ inst.supporters c, min ρc (b i) = inst.price) ∧
        (∃ i ∈ inst.supporters c, ρc ≤ b i) ∧ 0 ≤ ρc) := by
    intro c
    by_cases hc : inst.supporter_budget b c < inst.price
    · exact ⟨⊤, by simp [hc], fun ρc h => absurd h (by simp)⟩
    · push Not at hc
      obtain ⟨ρ, hρ0, hρsum, hρwit⟩ :=
        exists_waterfill_rho (inst.supporters c).card (inst.supporters c) b
          inst.price le_rfl (fun i _ => hb i) (price_pos inst)
          (by simpa [ABCInstance.supporter_budget] using hc)
      refine ⟨(ρ : RhoValue), ?_, ?_⟩
      · constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          exact absurd h (not_lt.mpr hc)
      · intro ρc h
        have hρρc : ρ = ρc := by exact_mod_cast h
        subst hρρc
        exact ⟨hρsum, hρwit, hρ0⟩
  choose rho h1 h2 using H
  exact ⟨rho, h1, h2⟩

/--
If some unselected candidate is affordable, a valid MES round can be executed
from the current state, and budgets remain nonnegative.
-/
lemma exists_mes_round [Nonempty V] (inst : ABCInstance V C k) (b : V → ℚ)
    (hb : ∀ i, 0 ≤ b i) (sel : Finset C)
    (haff : ∃ c ∈ inst.candidates \ sel, inst.price ≤ inst.supporter_budget b c) :
    ∃ r : MESRound V C inst, r.start_budgets = b ∧ r.already_selected = sel ∧
      (∀ i, 0 ≤ r.end_budgets i) := by
  obtain ⟨rho, hrho_top, hrho_fin⟩ := exists_rho_function inst b hb
  obtain ⟨c₀, hc₀_mem, hc₀_aff⟩ := haff
  obtain ⟨cstar, hcstar_mem, hcstar_min⟩ :=
    Finset.exists_min_image _ rho ⟨c₀, hc₀_mem⟩
  have hstar_ne_top : rho cstar ≠ ⊤ := by
    intro htop
    have h1 : rho cstar ≤ rho c₀ := hcstar_min c₀ hc₀_mem
    rw [htop, top_le_iff] at h1
    exact absurd ((hrho_top c₀).mp h1) (not_lt.mpr hc₀_aff)
  obtain ⟨ρstar, hρstar⟩ := WithTop.ne_top_iff_exists.mp hstar_ne_top
  obtain ⟨hsum, hwit, hρ0⟩ := hrho_fin cstar ρstar hρstar.symm
  refine ⟨{
    start_budgets := b
    end_budgets := fun i => if cstar ∈ inst.approves i
      then b i - min ρstar (b i) else b i
    rho := rho
    already_selected := sel
    selected := cstar
    selected_rho := ρstar
    selected_in_candidates := (Finset.mem_sdiff.mp hcstar_mem).1
    selected_not_prior := (Finset.mem_sdiff.mp hcstar_mem).2
    selected_rho_nonneg := hρ0
    rho_infinite_iff := fun c _ => hrho_top c
    rho_equality := fun c _ ρc h => (hrho_fin c ρc h).1
    rho_witness := fun c _ ρc h => (hrho_fin c ρc h).2.1
    selected_has_rho := hρstar.symm
    selected_minimal := hcstar_min
    budget_evolution := fun i _ => rfl
  }, rfl, rfl, ?_⟩
  intro i
  dsimp only
  split_ifs with h
  · have hle : min ρstar (b i) ≤ b i := min_le_right _ _
    linarith
  · exact hb i

-- ============================================================================
-- 3. PARAMETRIZED WITNESS (STARTING FROM AN ARBITRARY STATE)
-- ============================================================================

/--
An MES execution starting from a given budget vector `b0` and a given set
`sel0` of already-selected candidates. Mirrors `MESWitness` but with a
parameterized initial state; the extra field `selected_avoid` records that
newly selected candidates are fresh relative to `sel0`.
-/
structure MESWitnessFrom (V C : Type*) [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] {k : ℕ} (inst : ABCInstance V C k)
    (b0 : V → ℚ) (sel0 : Finset C) where
  num_rounds : ℕ
  rounds : Fin num_rounds → MESRound V C inst
  final_budgets : V → ℚ
  initial_budgets : (h : num_rounds > 0) → (rounds ⟨0, h⟩).start_budgets = b0
  initial_already_selected : (h : num_rounds > 0) →
    (rounds ⟨0, h⟩).already_selected = sel0
  budgets_linked : ∀ t : Fin num_rounds, ∀ h : t.val + 1 < num_rounds,
    (rounds t).end_budgets = (rounds ⟨t.val + 1, h⟩).start_budgets
  already_selected_linked : ∀ t : Fin num_rounds, ∀ h : t.val + 1 < num_rounds,
    (rounds ⟨t.val + 1, h⟩).already_selected =
      (rounds t).already_selected ∪ {(rounds t).selected}
  final_budgets_correct :
    if h : num_rounds > 0
    then final_budgets = (rounds ⟨num_rounds - 1, Nat.sub_lt h Nat.one_pos⟩).end_budgets
    else final_budgets = b0
  selected_avoid : ∀ t : Fin num_rounds, (rounds t).selected ∉ sel0
  selected_distinct : ∀ s t : Fin num_rounds, s ≠ t →
    (rounds s).selected ≠ (rounds t).selected
  termination : ∀ c ∈ inst.candidates, c ∉ sel0 →
    (∀ t : Fin num_rounds, (rounds t).selected ≠ c) →
    inst.supporter_budget final_budgets c < inst.price

/--
The empty execution, valid when no unselected candidate is affordable.
-/
def MESWitnessFrom.nil {inst : ABCInstance V C k} (b0 : V → ℚ) (sel0 : Finset C)
    (hterm : ∀ c ∈ inst.candidates, c ∉ sel0 →
      inst.supporter_budget b0 c < inst.price) :
    MESWitnessFrom V C inst b0 sel0 where
  num_rounds := 0
  rounds := fun t => t.elim0
  final_budgets := b0
  initial_budgets := fun h => absurd h (by omega)
  initial_already_selected := fun h => absurd h (by omega)
  budgets_linked := fun t => t.elim0
  already_selected_linked := fun t => t.elim0
  final_budgets_correct := by
    rw [dif_neg (by omega)]
  selected_avoid := fun t => t.elim0
  selected_distinct := fun s => s.elim0
  termination := fun c hc hc0 _ => hterm c hc hc0

/--
Prepend a round to an execution that starts from the round's end state.
-/
def MESWitnessFrom.cons {inst : ABCInstance V C k} (r : MESRound V C inst)
    (w : MESWitnessFrom V C inst r.end_budgets (r.already_selected ∪ {r.selected})) :
    MESWitnessFrom V C inst r.start_budgets r.already_selected where
  num_rounds := w.num_rounds + 1
  rounds := Fin.cons r w.rounds
  final_budgets := w.final_budgets
  initial_budgets := by
    intro h
    have h0 : (⟨0, h⟩ : Fin (w.num_rounds + 1)) = 0 := by
      apply Fin.ext
      simp
    rw [h0, Fin.cons_zero]
  initial_already_selected := by
    intro h
    have h0 : (⟨0, h⟩ : Fin (w.num_rounds + 1)) = 0 := by
      apply Fin.ext
      simp
    rw [h0, Fin.cons_zero]
  budgets_linked := by
    intro t ht
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ t
    · have hpos : 0 < w.num_rounds := by simpa using ht
      have h1 : (⟨(0 : Fin (w.num_rounds + 1)).val + 1, ht⟩ : Fin (w.num_rounds + 1)) =
          Fin.succ ⟨0, hpos⟩ := by
        apply Fin.ext
        simp
      rw [h1, Fin.cons_zero, Fin.cons_succ]
      exact (w.initial_budgets hpos).symm
    · have hj : j.val + 1 < w.num_rounds := by simpa using ht
      have h1 : (⟨(Fin.succ j).val + 1, ht⟩ : Fin (w.num_rounds + 1)) =
          Fin.succ ⟨j.val + 1, hj⟩ := by
        apply Fin.ext
        simp
      rw [h1, Fin.cons_succ, Fin.cons_succ]
      exact w.budgets_linked j hj
  already_selected_linked := by
    intro t ht
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ t
    · have hpos : 0 < w.num_rounds := by simpa using ht
      have h1 : (⟨(0 : Fin (w.num_rounds + 1)).val + 1, ht⟩ : Fin (w.num_rounds + 1)) =
          Fin.succ ⟨0, hpos⟩ := by
        apply Fin.ext
        simp
      rw [h1, Fin.cons_zero, Fin.cons_succ]
      exact w.initial_already_selected hpos
    · have hj : j.val + 1 < w.num_rounds := by simpa using ht
      have h1 : (⟨(Fin.succ j).val + 1, ht⟩ : Fin (w.num_rounds + 1)) =
          Fin.succ ⟨j.val + 1, hj⟩ := by
        apply Fin.ext
        simp
      rw [h1, Fin.cons_succ, Fin.cons_succ]
      exact w.already_selected_linked j hj
  final_budgets_correct := by
    rw [dif_pos (Nat.succ_pos w.num_rounds)]
    rcases Nat.eq_zero_or_pos w.num_rounds with h0 | hpos
    · have hfb := w.final_budgets_correct
      rw [dif_neg (by omega)] at hfb
      have hidx : (⟨w.num_rounds + 1 - 1,
          Nat.sub_lt (Nat.succ_pos w.num_rounds) Nat.one_pos⟩ : Fin (w.num_rounds + 1)) = 0 := by
        apply Fin.ext
        simp [h0]
      rw [hidx, Fin.cons_zero]
      exact hfb
    · have hfb := w.final_budgets_correct
      rw [dif_pos hpos] at hfb
      have hidx : (⟨w.num_rounds + 1 - 1,
          Nat.sub_lt (Nat.succ_pos w.num_rounds) Nat.one_pos⟩ : Fin (w.num_rounds + 1)) =
          Fin.succ ⟨w.num_rounds - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
        apply Fin.ext
        show w.num_rounds + 1 - 1 = (w.num_rounds - 1) + 1
        omega
      rw [hidx, Fin.cons_succ]
      exact hfb
  selected_avoid := by
    intro t
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ t
    · rw [Fin.cons_zero]
      exact r.selected_not_prior
    · rw [Fin.cons_succ]
      intro hmem
      exact w.selected_avoid j (Finset.mem_union_left _ hmem)
  selected_distinct := by
    intro s t hst
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ s
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ t
      · exact absurd rfl hst
      · rw [Fin.cons_zero, Fin.cons_succ]
        intro heq
        exact w.selected_avoid j (Finset.mem_union_right _
          (by rw [← heq]; exact Finset.mem_singleton_self _))
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ t
      · rw [Fin.cons_succ, Fin.cons_zero]
        intro heq
        exact w.selected_avoid i (Finset.mem_union_right _
          (by rw [heq]; exact Finset.mem_singleton_self _))
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact w.selected_distinct i j (fun h => hst (by rw [h]))
  termination := by
    intro c hc hc_avoid hc_sel
    have hcr : r.selected ≠ c := by
      have h0 := hc_sel 0
      rwa [Fin.cons_zero] at h0
    have hc_avoid' : c ∉ r.already_selected ∪ {r.selected} := by
      rw [Finset.mem_union, Finset.mem_singleton]
      rintro (h | h)
      · exact hc_avoid h
      · exact hcr h.symm
    have hc_sel' : ∀ t : Fin w.num_rounds, (w.rounds t).selected ≠ c := by
      intro t
      have hs := hc_sel (Fin.succ t)
      rwa [Fin.cons_succ] at hs
    exact w.termination c hc hc_avoid' hc_sel'

-- ============================================================================
-- 4. EXISTENCE OF A FULL EXECUTION
-- ============================================================================

/--
From any state with nonnegative budgets there is a maximal MES execution:
recurse on the number of unselected candidates.
-/
lemma exists_mes_witness_from [Nonempty V] (inst : ABCInstance V C k) :
    ∀ (n : ℕ) (b0 : V → ℚ) (sel0 : Finset C),
      (inst.candidates \ sel0).card ≤ n → (∀ i, 0 ≤ b0 i) →
      Nonempty (MESWitnessFrom V C inst b0 sel0) := by
  intro n
  induction n with
  | zero =>
    intro b0 sel0 hcard hb
    refine ⟨MESWitnessFrom.nil b0 sel0 ?_⟩
    intro c hc hc0
    have hempty : inst.candidates \ sel0 = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hmem : c ∈ inst.candidates \ sel0 := Finset.mem_sdiff.mpr ⟨hc, hc0⟩
    rw [hempty] at hmem
    exact absurd hmem (Finset.notMem_empty c)
  | succ n ih =>
    intro b0 sel0 hcard hb
    by_cases haff : ∃ c ∈ inst.candidates \ sel0,
        inst.price ≤ inst.supporter_budget b0 c
    · obtain ⟨r, hr_start, hr_sel, hr_end⟩ := exists_mes_round inst b0 hb sel0 haff
      have hsel_mem : r.selected ∈ inst.candidates \ sel0 :=
        Finset.mem_sdiff.mpr ⟨r.selected_in_candidates, hr_sel ▸ r.selected_not_prior⟩
      have hcard' : (inst.candidates \ (r.already_selected ∪ {r.selected})).card ≤ n := by
        rw [hr_sel]
        have hsub : inst.candidates \ (sel0 ∪ {r.selected}) ⊆
            (inst.candidates \ sel0).erase r.selected := by
          intro c hc
          rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hc
          rw [Finset.mem_erase, Finset.mem_sdiff]
          exact ⟨fun h => hc.2 (Or.inr h), hc.1, fun h => hc.2 (Or.inl h)⟩
        have hcard_erase : ((inst.candidates \ sel0).erase r.selected).card =
            (inst.candidates \ sel0).card - 1 :=
          Finset.card_erase_of_mem hsel_mem
        have hpos : 0 < (inst.candidates \ sel0).card :=
          Finset.card_pos.mpr ⟨r.selected, hsel_mem⟩
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨tail⟩ := ih r.end_budgets (r.already_selected ∪ {r.selected}) hcard' hr_end
      rw [← hr_start, ← hr_sel]
      exact ⟨MESWitnessFrom.cons r tail⟩
    · push Not at haff
      exact ⟨MESWitnessFrom.nil b0 sel0 (fun c hc hc0 =>
        haff c (Finset.mem_sdiff.mpr ⟨hc, hc0⟩))⟩

/--
Convert an execution from the initial state (unit budgets, nothing selected)
into an `MESWitness`.
-/
def MESWitnessFrom.toMESWitness {inst : ABCInstance V C k}
    (w : MESWitnessFrom V C inst (fun _ => 1) ∅) : MESWitness V C inst where
  num_rounds := w.num_rounds
  rounds := w.rounds
  final_budgets := w.final_budgets
  initial_budgets := w.initial_budgets
  initial_already_selected := w.initial_already_selected
  budgets_linked := w.budgets_linked
  already_selected_linked := w.already_selected_linked
  final_budgets_correct := w.final_budgets_correct
  selected_distinct := w.selected_distinct
  termination := fun c hc hsel =>
    w.termination c hc (Finset.notMem_empty c) hsel

/--
**MES executions always exist.**
-/
theorem exists_mes_witness [Nonempty V] (inst : ABCInstance V C k) :
    Nonempty (MESWitness V C inst) := by
  obtain ⟨w⟩ := exists_mes_witness_from inst (inst.candidates \ ∅).card
    (fun _ => 1) ∅ le_rfl (fun _ => by norm_num)
  exact ⟨w.toMESWitness⟩

/--
**MES outcomes always exist**, so `mes_satisfies_ejr` is non-vacuous.
-/
theorem exists_mes_outcome [Nonempty V] (inst : ABCInstance V C k) :
    ∃ W, inst.is_mes_outcome W := by
  obtain ⟨w⟩ := exists_mes_witness inst
  exact ⟨w.committee, w, rfl⟩

-- ============================================================================
-- 5. AT MOST k ROUNDS
-- ============================================================================

/--
Each MES round extracts exactly `price = n/k` from a total initial budget
of n, so an execution has at most k rounds.
-/
theorem MESWitness.num_rounds_le [Nonempty V] {inst : ABCInstance V C k}
    (w : MESWitness V C inst) : w.num_rounds ≤ k := by
  -- total payments equal num_rounds * price
  have hpay : ∑ i : V, total_paid w i = w.num_rounds * inst.price := by
    unfold total_paid
    rw [Finset.sum_comm]
    have hround : ∀ t : Fin w.num_rounds,
        (∑ i : V, if (w.rounds t).selected ∈ inst.approves i
          then min (w.rounds t).selected_rho ((w.rounds t).start_budgets i)
          else 0) = inst.price := by
      intro t
      rw [← Finset.sum_filter]
      exact (w.rounds t).rho_equality _ (w.rounds t).selected_in_candidates _
        (w.rounds t).selected_has_rho
    rw [Finset.sum_congr rfl (fun t _ => hround t), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- each voter pays at most their unit budget
  have hle1 : ∀ i : V, total_paid w i ≤ 1 := by
    intro i
    have h1 := final_budget_eq w i (inst.mem_voters i)
    have h2 := final_budget_nonneg w i (inst.mem_voters i)
    linarith
  have hsum_le : (w.num_rounds : ℚ) * inst.price ≤ Fintype.card V := by
    rw [← hpay]
    calc ∑ i : V, total_paid w i
        ≤ ∑ _i : V, (1 : ℚ) := Finset.sum_le_sum (fun i _ => hle1 i)
      _ = Fintype.card V := by simp
  have hprice : inst.price = (Fintype.card V : ℚ) / k := by
    unfold price
    simp
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hk : (0 : ℚ) < k := by exact_mod_cast inst.k_pos
  rw [hprice, ← mul_div_assoc, div_le_iff₀ hk] at hsum_le
  -- num_rounds * n ≤ n * k  →  num_rounds ≤ k
  rw [mul_comm (Fintype.card V : ℚ) (k : ℚ)] at hsum_le
  have hfinal : (w.num_rounds : ℚ) ≤ k := le_of_mul_le_mul_right hsum_le hn
  exact_mod_cast hfinal

/--
Any MES outcome has at most k members.
-/
lemma mes_outcome_card_le [Nonempty V] {inst : ABCInstance V C k} {W : Finset C}
    (h : inst.is_mes_outcome W) : W.card ≤ k := by
  obtain ⟨w, hw⟩ := h
  rw [← hw, committee_card inst w]
  exact w.num_rounds_le

-- ============================================================================
-- 6. EJR COMMITTEES OF SIZE k ALWAYS EXIST
-- ============================================================================

/--
EJR is preserved under supersets: enlarging a committee cannot break EJR.
-/
lemma is_ejr_mono (inst : ABCInstance V C k) {W W' : Finset C} (hWW' : W ⊆ W')
    (h : inst.is_ejr W) : inst.is_ejr W' := by
  intro S l hS hl hcoh
  obtain ⟨i, hi, hu⟩ := h S l hS hl hcoh
  exact ⟨i, hi, le_trans hu (Finset.card_le_card
    (Finset.inter_subset_inter hWW' (Finset.Subset.refl _)))⟩

/--
**EJR existence via MES:** every instance admits a committee of size exactly
k satisfying EJR — take an MES outcome (at most k members) and pad it with
arbitrary candidates.
-/
theorem exists_ejr_committee [Nonempty V] (inst : ABCInstance V C k) :
    ∃ W ⊆ inst.candidates, W.card = k ∧ inst.is_ejr W := by
  obtain ⟨W₀, hW₀⟩ := exists_mes_outcome inst
  obtain ⟨W, hW₀W, hWcard⟩ := Finset.exists_superset_card_eq
    (mes_outcome_card_le hW₀) (by simpa using inst.k_le_m)
  exact ⟨W, Finset.subset_univ W, hWcard,
    is_ejr_mono inst hW₀W (mes_satisfies_ejr inst W₀ hW₀)⟩

end ABCInstance
