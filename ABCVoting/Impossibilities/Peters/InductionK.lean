import ABCVoting.ABCRule
import ABCVoting.Axioms.Efficiency
import ABCVoting.Axioms.Proportionality
import ABCVoting.Axioms.Strategyproofness
import ABCVoting.Impossibilities.Peters.RestrictToPlentiful
import ABCVoting.Impossibilities.Peters.SingletonApprovers

open Finset BigOperators ABCInstance

/-!
# Induction on Committee Size (Lemma 7 from Peters)

This file proves that if there exists a rule satisfying the axioms for
committee size k+1 (with k+1 voters and k+2 candidates), then there exists
such a rule for committee size k (with k voters and k+1 candidates).

The construction adds:
1. A dummy voter who approves only a new dummy candidate
2. A dummy candidate approved only by the dummy voter

By the singleton approvers lemma, the dummy candidate is always elected.
Removing it from the committee gives a size-k committee for the original instance.
-/

namespace Peters.InductionK

open Peters.SingletonApprovers

lemma mem_approvedCandidates_iff_exists
    {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}
    (inst : ABCInstance V C k) (c : C) :
    c ∈ inst.approvedCandidates ↔ ∃ v : V, c ∈ inst.approves v := by
  simp [ABCInstance.approvedCandidates]

-- ============================================================================
-- TYPE MAPPINGS
-- ============================================================================

/--
Embed a voter from Fin k into Fin (k+1).
-/
def embed_voter (k : ℕ) : Fin k → Fin (k + 1) :=
  fun v => ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩

lemma embed_voter_injective (k : ℕ) : Function.Injective (embed_voter k) := by
  intro v1 v2 h
  simp [embed_voter, Fin.mk.injEq] at h
  exact Fin.ext h

/--
The dummy voter is the last one (index k).
-/
def dummy_voter (k : ℕ) : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩

/--
Embed a candidate from Fin (k+1) into Fin (k+2).
-/
def embed_candidate (k : ℕ) : Fin (k + 1) → Fin (k + 2) :=
  fun c => ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩

lemma embed_candidate_injective (k : ℕ) : Function.Injective (embed_candidate k) := by
  intro c1 c2 h
  simp [embed_candidate, Fin.mk.injEq] at h
  exact Fin.ext h

/--
The dummy candidate is the last one (index k+1).
-/
def dummy_candidate (k : ℕ) : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self (k + 1)⟩

lemma dummy_not_embedded (k : ℕ) (c : Fin (k + 1)) :
    embed_candidate k c ≠ dummy_candidate k := by
  simp [embed_candidate, dummy_candidate, Fin.mk.injEq]
  exact Nat.ne_of_lt c.isLt

-- ============================================================================
-- INSTANCE EXTENSION
-- ============================================================================

/--
Given an instance with k voters and k+1 candidates (committee size k),
create an instance with k+1 voters and k+2 candidates (committee size k+1).

The new voter (dummy) approves only the new candidate (dummy).
-/
def extend_instance (k : ℕ) (inst : ABCInstance (Fin k) (Fin (k + 1)) k) :
    ABCInstance (Fin (k + 1)) (Fin (k + 2)) (k + 1) where
  approves := fun v =>
    if h : v.val < k then
      -- Original voter: embed their approval set
      (inst.approves ⟨v.val, h⟩).map ⟨embed_candidate k, embed_candidate_injective k⟩
    else
      -- Dummy voter: approves only dummy candidate
      {dummy_candidate k}
  k_pos := Nat.succ_pos k
  k_le_m := by
    simpa [Fintype.card_fin] using (Nat.le_succ (k + 1))

lemma extend_candidates_card_eq (k : ℕ) (inst : ABCInstance (Fin k) (Fin (k + 1)) k) :
    (extend_instance k inst).candidates.card = inst.candidates.card + 1 := by
  simp [ABCInstance.candidates]

lemma extend_candidates_card_bounds (k : ℕ) (inst : ABCInstance (Fin k) (Fin (k + 1)) k) :
    k + 1 ≤ (extend_instance k inst).candidates.card ∧
      (extend_instance k inst).candidates.card ≤ k + 2 := by
  constructor
  · simpa [ABCInstance.candidates] using (Nat.le_succ (k + 1))
  · simp [ABCInstance.candidates]

lemma plentiful_extend_instance (k : ℕ) (inst : ABCInstance (Fin k) (Fin (k + 1)) k) :
    inst.plentiful → (extend_instance k inst).plentiful := by
  classical
  intro hpl
  let emb : Fin (k + 1) ↪ Fin (k + 2) := ⟨embed_candidate k, embed_candidate_injective k⟩
  have hsubset :
      inst.approvedCandidates.map emb ∪ {dummy_candidate k} ⊆
        (extend_instance k inst).approvedCandidates := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_map.1 hx with ⟨c, hc, rfl⟩
      rcases (mem_approvedCandidates_iff_exists inst c).1 hc with ⟨v, hcv⟩
      have hmem :
          embed_candidate k c ∈ (extend_instance k inst).approves (embed_voter k v) := by
        have hlt : (embed_voter k v).val < k := by
          simpa [embed_voter] using v.isLt
        have hvEq : (⟨(embed_voter k v).val, hlt⟩ : Fin k) = v := by
          apply Fin.ext
          simp [embed_voter]
        have hmap : embed_candidate k c ∈ (inst.approves v).map emb :=
          Finset.mem_map.2 ⟨c, hcv, rfl⟩
        simpa [extend_instance, hlt, emb, hvEq] using hmap
      exact (mem_approvedCandidates_iff_exists (extend_instance k inst) (embed_candidate k c)).2
        ⟨embed_voter k v, hmem⟩
    · have hx' : x = dummy_candidate k := by
        simpa using (Finset.mem_singleton.1 hx)
      subst hx'
      have hmem : dummy_candidate k ∈ (extend_instance k inst).approves (dummy_voter k) := by
        have hlt : ¬(dummy_voter k).val < k := by simp [dummy_voter]
        simp [extend_instance, dummy_voter]
      exact (mem_approvedCandidates_iff_exists (extend_instance k inst) (dummy_candidate k)).2
        ⟨dummy_voter k, hmem⟩
  have hcard_map : (inst.approvedCandidates.map emb).card = inst.approvedCandidates.card := by
    simpa using (Finset.card_map (s := inst.approvedCandidates) emb)
  have hdummy : dummy_candidate k ∉ inst.approvedCandidates.map emb := by
    intro hx
    rcases Finset.mem_map.1 hx with ⟨c, _, hEq⟩
    exact dummy_not_embedded k c (by simpa [emb] using hEq)
  have hdisj : Disjoint (inst.approvedCandidates.map emb) {dummy_candidate k} :=
    Finset.disjoint_singleton_right.2 hdummy
  have hcard_union :
      (inst.approvedCandidates.map emb ∪ {dummy_candidate k}).card =
        (inst.approvedCandidates.map emb).card + 1 := by
    simpa [Finset.card_singleton] using Finset.card_union_of_disjoint hdisj
  have hcard_subset :
      (inst.approvedCandidates.map emb ∪ {dummy_candidate k}).card ≤
        (extend_instance k inst).approvedCandidates.card :=
    Finset.card_le_card hsubset
  have hcard_le :
      inst.approvedCandidates.card + 1 ≤ (extend_instance k inst).approvedCandidates.card := by
    calc
      inst.approvedCandidates.card + 1
          = (inst.approvedCandidates.map emb ∪ {dummy_candidate k}).card := by
            calc
              inst.approvedCandidates.card + 1
                  = (inst.approvedCandidates.map emb).card + 1 := by simpa [hcard_map]
              _ = (inst.approvedCandidates.map emb ∪ {dummy_candidate k}).card := by
                  simpa using hcard_union.symm
      _ ≤ (extend_instance k inst).approvedCandidates.card := hcard_subset
  have : k + 1 ≤ (extend_instance k inst).approvedCandidates.card := by
    have : k ≤ inst.approvedCandidates.card := hpl
    exact le_trans (Nat.add_le_add_right this 1) hcard_le
  simpa [ABCInstance.plentiful] using this

/--
The dummy candidate is approved only by the dummy voter.
This means its singleton party has size 1, which equals (k+1)/(k+1) = 1.
-/
lemma dummy_singleton_party (k : ℕ) (inst : ABCInstance (Fin k) (Fin (k + 1)) k) :
    (extend_instance k inst).singleton_party (dummy_candidate k) =
    {dummy_voter k} := by
  classical
  ext v
  constructor
  · intro hv
    rcases Finset.mem_filter.1 hv with ⟨_, happ⟩
    by_cases hlt : v.val < k
    · have hmem_dummy : dummy_candidate k ∈ (extend_instance k inst).approves v := by
        simpa [happ] using (Finset.mem_singleton_self (dummy_candidate k))
      have hmem_map :
          dummy_candidate k ∈ (inst.approves ⟨v.val, hlt⟩).map
            ⟨embed_candidate k, embed_candidate_injective k⟩ := by
        simpa [extend_instance, hlt] using hmem_dummy
      rcases Finset.mem_map.1 hmem_map with ⟨c, _, hc⟩
      exact (dummy_not_embedded k c hc).elim
    · have hge : k ≤ v.val := Nat.le_of_not_lt hlt
      have hle : v.val ≤ k := Nat.le_of_lt_succ v.isLt
      have hEq : v.val = k := Nat.le_antisymm hle hge
      exact Finset.mem_singleton.2 (Fin.ext hEq)
  · intro hv
    rcases Finset.mem_singleton.1 hv with rfl
    apply Finset.mem_filter.2
    refine ⟨?_, ?_⟩
    · simp [ABCInstance.voters]
    · have hlt : ¬(dummy_voter k).val < k := by simp [dummy_voter]
      simp [extend_instance, dummy_voter]

lemma dummy_supporters (k : ℕ) (inst : ABCInstance (Fin k) (Fin (k + 1)) k) :
    (extend_instance k inst).supporters (dummy_candidate k) = {dummy_voter k} := by
  classical
  ext v
  simp only [ABCInstance.supporters, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro hv
    rcases hv with ⟨_, happ⟩
    by_cases hlt : v.val < k
    · -- embedded voter: dummy candidate not approved
      have : dummy_candidate k ∉ (extend_instance k inst).approves v := by
        simp [extend_instance, hlt, dummy_not_embedded]
      exact (False.elim ((this happ)))
    · have hge : k ≤ v.val := Nat.le_of_not_lt hlt
      have hle : v.val ≤ k := Nat.le_of_lt_succ v.isLt
      have hEq : v.val = k := Nat.le_antisymm hle hge
      exact Fin.ext hEq
  · intro hv
    rw [hv]
    refine ⟨?_, ?_⟩
    · simp [ABCInstance.voters]
    · simp [extend_instance, dummy_voter]

lemma dummy_exclusive_singleton (k : ℕ) (inst : ABCInstance (Fin k) (Fin (k + 1)) k) :
    is_exclusive_singleton (extend_instance k inst) (dummy_candidate k) := by
  refine ⟨?_, ?_⟩
  · -- singleton party nonempty
    rw [dummy_singleton_party (k := k) inst]
    exact Finset.singleton_nonempty _
  · -- supporters = singleton_party
    rw [dummy_supporters (k := k) inst, dummy_singleton_party (k := k) inst]

lemma dummy_in_resolute_extend (k : ℕ)
    (f : ABCRule (Fin (k + 1)) (Fin (k + 2)) (k + 1))
    (hwf : IsWellFormedOnPlentiful f) (hres : f.IsResolute)
    (hprop : f.SatisfiesProportionality)
    (hsp : Peters.SatisfiesResoluteStrategyproofnessOnPlentiful f)
    (inst : ABCInstance (Fin k) (Fin (k + 1)) k) (hpl : inst.plentiful) :
    dummy_candidate k ∈ f.resolute_committee (extend_instance k inst) hres := by
  classical
  have hcand : dummy_candidate k ∈ (extend_instance k inst).candidates := by
    simp [ABCInstance.candidates]
  have hm : (extend_instance k inst).candidates.card = k + 2 := by
    simp [ABCInstance.candidates]
  have hsing : (extend_instance k inst).singleton_party_size (dummy_candidate k) = 1 := by
    have hsize := ABCInstance.singleton_party_size_eq_card
      (inst := extend_instance k inst) (c := dummy_candidate k)
    have hparty := dummy_singleton_party (k := k) inst
    calc
      (extend_instance k inst).singleton_party_size (dummy_candidate k)
          = ((extend_instance k inst).singleton_party (dummy_candidate k)).card := hsize
      _ = ({dummy_voter k} : Finset (Fin (k + 1))).card := by simpa [hparty]
      _ = 1 := by simp
  have hvoters : (extend_instance k inst).voters.card = k + 1 := by
    simp [ABCInstance.voters]
  have h_size : (extend_instance k inst).singleton_party_size (dummy_candidate k) * (k + 1) ≥
      (extend_instance k inst).voters.card := by
    simpa [hsing, hvoters]
  have hexcl : is_exclusive_singleton (extend_instance k inst) (dummy_candidate k) :=
    dummy_exclusive_singleton (k := k) inst
  have hpl_ext : (extend_instance k inst).plentiful :=
    plentiful_extend_instance (k := k) inst hpl
  exact singleton_approvers_elected (inst := extend_instance k inst) (c := dummy_candidate k)
    hcand hm h_size hexcl f hwf hres hprop hsp hpl_ext


-- ============================================================================
-- COMMITTEE PROJECTION (DROP DUMMY CANDIDATE)
-- ============================================================================

/--
Project a committee in `Fin (k+2)` to one in `Fin (k+1)` by dropping the last element.
-/
def project_committee (k : ℕ) (W : Finset (Fin (k + 2))) : Finset (Fin (k + 1)) :=
  W.filterMap (fun c =>
    if h : c.val < k + 1 then some ⟨c.val, h⟩ else none) (by
      intro c1 c2 b hb1 hb2
      have hb1' :
          (if h : c1.val < k + 1 then some ⟨c1.val, h⟩ else none) = some b := by
        simpa [Option.mem_def] using hb1
      have hb2' :
          (if h : c2.val < k + 1 then some ⟨c2.val, h⟩ else none) = some b := by
        simpa [Option.mem_def] using hb2
      by_cases h1 : c1.val < k + 1
      · have hb1'' : (⟨c1.val, h1⟩ : Fin (k + 1)) = b := by
          simpa [h1] using hb1'
        by_cases h2 : c2.val < k + 1
        · have hb2'' : (⟨c2.val, h2⟩ : Fin (k + 1)) = b := by
            simpa [h2] using hb2'
          have : c1.val = c2.val := by
            have := congrArg Fin.val (hb1''.trans hb2''.symm)
            simpa using this
          exact Fin.ext this
        · have : (none : Option (Fin (k + 1))) = some b := by
            simpa [h2] using hb2'
          cases this
      · have : (none : Option (Fin (k + 1))) = some b := by
          simpa [h1] using hb1'
        cases this)

lemma mem_project_committee_iff (k : ℕ) (W : Finset (Fin (k + 2))) (c : Fin (k + 1)) :
    c ∈ project_committee k W ↔ embed_candidate k c ∈ W := by
  classical
  constructor
  · intro hc
    rcases (by
        simpa [project_committee] using hc) with ⟨c', hc'W, hc'⟩
    by_cases hlt : c'.val < k + 1
    · have hc'' : (⟨c'.val, hlt⟩ : Fin (k + 1)) = c := by
        rcases hc' with ⟨h, hc'⟩
        apply Fin.ext
        exact congrArg Fin.val hc'
      have hval : c'.val = c.val := by
        have := congrArg Fin.val hc''
        simpa using this
      have : c' = embed_candidate k c := by
        apply Fin.ext
        simpa [embed_candidate, hval]
      simpa [this] using hc'W
    · rcases hc' with ⟨h, _⟩
      omega
  · intro hcW
    have hlt : (embed_candidate k c).val < k + 1 := by
      simpa [embed_candidate] using c.isLt
    have hEq : (⟨(embed_candidate k c).val, hlt⟩ : Fin (k + 1)) = c := by
      apply Fin.ext
      simp [embed_candidate]
    have hex :
        ∃ a ∈ W,
          (if h : a.val < k + 1 then some ⟨a.val, h⟩ else none) = some c := by
      refine ⟨embed_candidate k c, hcW, ?_⟩
      simp [hlt, hEq]
    simpa [project_committee] using hex

lemma map_project_committee_eq_of_not_dummy (k : ℕ) (W : Finset (Fin (k + 2)))
    (hdummy : dummy_candidate k ∉ W) :
    (project_committee k W).map ⟨embed_candidate k, embed_candidate_injective k⟩ = W := by
  classical
  let emb : Fin (k + 1) ↪ Fin (k + 2) := ⟨embed_candidate k, embed_candidate_injective k⟩
  ext x
  constructor
  · intro hx
    rcases Finset.mem_map.1 hx with ⟨c, hc, rfl⟩
    exact (mem_project_committee_iff (k := k) (W := W) (c := c)).1 hc
  · intro hxW
    have hxne : x ≠ dummy_candidate k := by
      intro hxEq
      exact hdummy (hxEq ▸ hxW)
    have hxval_ne : x.val ≠ k + 1 := by
      intro hxval
      apply hxne
      apply Fin.ext
      simpa [dummy_candidate, hxval]
    have hxval_le : x.val ≤ k + 1 := Nat.le_of_lt_succ x.isLt
    have hxlt : x.val < k + 1 := Nat.lt_of_le_of_ne hxval_le hxval_ne
    let c : Fin (k + 1) := ⟨x.val, hxlt⟩
    have hxc : emb c = x := by
      apply Fin.ext
      rfl
    have hcW : emb c ∈ W := by simpa [hxc] using hxW
    have hcproj : c ∈ project_committee k W :=
      (mem_project_committee_iff (k := k) (W := W) (c := c)).2 hcW
    exact Finset.mem_map.2 ⟨c, hcproj, hxc⟩

lemma map_project_committee_eq_erase_dummy (k : ℕ) (W : Finset (Fin (k + 2))) :
    (project_committee k W).map ⟨embed_candidate k, embed_candidate_injective k⟩ =
      W.erase (dummy_candidate k) := by
  classical
  let emb : Fin (k + 1) ↪ Fin (k + 2) := ⟨embed_candidate k, embed_candidate_injective k⟩
  ext x
  constructor
  · intro hx
    rcases Finset.mem_map.1 hx with ⟨c, hc, rfl⟩
    have hcW : embed_candidate k c ∈ W :=
      (mem_project_committee_iff (k := k) (W := W) (c := c)).1 hc
    refine Finset.mem_erase.2 ?_
    exact ⟨dummy_not_embedded k c, hcW⟩
  · intro hx
    rcases Finset.mem_erase.1 hx with ⟨hxne, hxW⟩
    have hxval_ne : x.val ≠ k + 1 := by
      intro hxval
      apply hxne
      apply Fin.ext
      simpa [dummy_candidate, hxval]
    have hxval_le : x.val ≤ k + 1 := Nat.le_of_lt_succ x.isLt
    have hxlt : x.val < k + 1 := Nat.lt_of_le_of_ne hxval_le hxval_ne
    let c : Fin (k + 1) := ⟨x.val, hxlt⟩
    have hxc : emb c = x := by
      apply Fin.ext
      rfl
    have hcW : emb c ∈ W := by simpa [hxc] using hxW
    have hcproj : c ∈ project_committee k W :=
      (mem_project_committee_iff (k := k) (W := W) (c := c)).2 hcW
    exact Finset.mem_map.2 ⟨c, hcproj, hxc⟩

-- ============================================================================
-- INDUCED RULE
-- ============================================================================

/--
Given a rule f for k+1 voters and k+2 candidates (size k+1),
induce a rule for k voters and k+1 candidates (size k).

The induced rule:
1. Extends the instance by adding dummy voter/candidate
2. Applies f (which always includes dummy candidate by singleton approvers lemma)
3. Removes the dummy candidate from the result
-/
noncomputable def induced_rule (k : ℕ)
    (f : ABCRule (Fin (k + 1)) (Fin (k + 2)) (k + 1))
    (hres : f.IsResolute)
  (_hprop : f.SatisfiesProportionality)
  (_hsp : Peters.SatisfiesResoluteStrategyproofnessOnPlentiful f) :
    ABCRule (Fin k) (Fin (k + 1)) k := by
  classical
  let g : ResoluteABCRule (Fin k) (Fin (k + 1)) k :=
    fun inst =>
      project_committee k (f.resolute_committee (extend_instance k inst) hres)
  refine g.toABCRule ?_
  intro inst inst' ha
  have hcomm :
      f.resolute_committee (extend_instance k inst) hres =
        f.resolute_committee (extend_instance k inst') hres := by
    apply ABCRule.resolute_ballot_ext (f := f)
      (inst := extend_instance k inst) (inst' := extend_instance k inst') (hres := hres)
    intro v
    by_cases hlt : v.val < k
    · have hvEq : (⟨v.val, hlt⟩ : Fin k) = ⟨v.val, hlt⟩ := rfl
      have ha0 : inst.approves ⟨v.val, hlt⟩ = inst'.approves ⟨v.val, hlt⟩ :=
        ha ⟨v.val, hlt⟩
      simp [extend_instance, hlt, ha0, hvEq]
    · simp [extend_instance, hlt]
  simp [g, hcomm]

lemma induced_rule_wellFormed (k : ℕ)
    (f : ABCRule (Fin (k + 1)) (Fin (k + 2)) (k + 1))
    (hres : f.IsResolute)
    (hwf : IsWellFormedOnPlentiful f)
    (hprop : f.SatisfiesProportionality)
    (hsp : Peters.SatisfiesResoluteStrategyproofnessOnPlentiful f) :
    IsWellFormedOnPlentiful (induced_rule k f hres hprop hsp) := by
  classical
  intro inst hpl
  let extInst := extend_instance k inst
  have hpl_ext : extInst.plentiful := plentiful_extend_instance (k := k) inst hpl
  have hW_ext_mem := f.resolute_committee_mem extInst hres
  have hW_ext_card : (f.resolute_committee extInst hres).card = k + 1 := by
    have h := (hwf extInst hpl_ext).2 _ hW_ext_mem
    simpa using h.1
  have hW_ext_sub : f.resolute_committee extInst hres ⊆ extInst.candidates :=
    (hwf extInst hpl_ext).2 _ hW_ext_mem |>.2
  have hdummy_in : dummy_candidate k ∈ f.resolute_committee extInst hres :=
    dummy_in_resolute_extend (k := k) f hwf hres hprop hsp inst hpl

  let W := project_committee k (f.resolute_committee extInst hres)
  have hW_mem : W ∈ induced_rule k f hres hprop hsp inst := by
    simp [induced_rule, ResoluteABCRule.toABCRule, W, extInst]

  refine ⟨?_, ?_⟩
  · exact ⟨W, hW_mem⟩
  · intro W' hW'
    have hW_eq : W' = W := by
      simpa [induced_rule, ResoluteABCRule.toABCRule, W] using hW'
    subst hW_eq
    have hcard_erase : ((f.resolute_committee extInst hres).erase (dummy_candidate k)).card = k := by
      have := Finset.card_erase_add_one hdummy_in
      linarith [hW_ext_card]
    have hmap_eq : (W.map ⟨embed_candidate k, embed_candidate_injective k⟩) =
        (f.resolute_committee extInst hres).erase (dummy_candidate k) :=
      map_project_committee_eq_erase_dummy (k := k) (W := f.resolute_committee extInst hres)
    have hcard_W : W.card = k := by
      have hmap_card : (W.map ⟨embed_candidate k, embed_candidate_injective k⟩).card = W.card := by
        simp
      have hmap_card' : (W.map ⟨embed_candidate k, embed_candidate_injective k⟩).card = k := by
        simpa [hmap_eq] using hcard_erase
      linarith
    have hsub_W : W ⊆ inst.candidates := by
      intro c hc
      simp [ABCInstance.candidates]
    exact ⟨hcard_W, hsub_W⟩

-- ============================================================================
-- MAIN INDUCTION LEMMA
-- ============================================================================

/--
Lemma 7 (Peters): If there exists a rule satisfying the axioms for
committee size k+1 (with k+1 voters and k+2 candidates), then there exists
such a rule for committee size k (with k voters and k+1 candidates).
-/
theorem induction_k (k : ℕ) (_hk : 2 ≤ k)
    (f : ABCRule (Fin (k + 1)) (Fin (k + 2)) (k + 1))
    (hwf : IsWellFormedOnPlentiful f)
    (hres : f.IsResolute)
    (heff : f.SatisfiesWeakEfficiency)
    (hprop : f.SatisfiesProportionality)
    (hsp : Peters.SatisfiesResoluteStrategyproofnessOnPlentiful f) :
    ∃ (f' : ABCRule (Fin k) (Fin (k + 1)) k),
      IsWellFormedOnPlentiful f' ∧
      f'.IsResolute ∧
      f'.SatisfiesWeakEfficiency ∧
      f'.SatisfiesProportionality ∧
      Peters.SatisfiesResoluteStrategyproofnessOnPlentiful f' := by
  classical
  let f' : ABCRule (Fin k) (Fin (k + 1)) k := induced_rule k f hres hprop hsp
  have f'wf : IsWellFormedOnPlentiful f' :=
    induced_rule_wellFormed (k := k) (f := f) hres hwf hprop hsp
  refine ⟨f', f'wf, ?_, ?_, ?_, ?_⟩
  · -- resolute
    intro inst
    simp [f', induced_rule, ResoluteABCRule.toABCRule]
  · -- weak efficiency (on plentiful instances)
    intro inst hpl W hW c hc
    have hW' :
        W = project_committee k (f.resolute_committee (extend_instance k inst) hres) := by
      simpa [f', induced_rule, ResoluteABCRule.toABCRule] using hW
    subst hW'
    have hpl_ext : (extend_instance k inst).plentiful :=
      plentiful_extend_instance (k := k) inst hpl
    have hc_ext :
        embed_candidate k c ∈ f.resolute_committee (extend_instance k inst) hres :=
      (mem_project_committee_iff (k := k)
        (W := f.resolute_committee (extend_instance k inst) hres) (c := c)).1 hc
    intro hunapp
    have hunapp_ext : (extend_instance k inst).is_unapproved (embed_candidate k c) := by
      intro v _hvv
      intro hmem
      by_cases hlt : v.val < k
      · have hun0 : c ∉ inst.approves ⟨v.val, hlt⟩ := hunapp ⟨v.val, hlt⟩ (by simp)
        have hmem' : embed_candidate k c ∈ (inst.approves ⟨v.val, hlt⟩).map
            ⟨embed_candidate k, embed_candidate_injective k⟩ := by
          simpa [extend_instance, hlt] using hmem
        rcases Finset.mem_map.1 hmem' with ⟨c0, hc0, hEq⟩
        have hEq0 : c0 = c := by
          apply embed_candidate_injective k
          simpa using hEq
        subst hEq0
        exact hun0 hc0
      · have hmem' : embed_candidate k c ∈ ({dummy_candidate k} : Finset (Fin (k + 2))) := by
          simpa [extend_instance, hlt] using hmem
        have hEq : embed_candidate k c = dummy_candidate k := by
          simpa using (Finset.mem_singleton.1 hmem')
        exact (dummy_not_embedded k c hEq).elim
    exact (heff (extend_instance k inst) hpl_ext
      (f.resolute_committee (extend_instance k inst) hres)
      (f.resolute_committee_mem (extend_instance k inst) hres)
      (embed_candidate k c) hc_ext) hunapp_ext
  · -- proportionality
    intro inst cand hpl hcand hquota W hW
    have hW' :
        W = project_committee k (f.resolute_committee (extend_instance k inst) hres) := by
      simpa [f', induced_rule, ResoluteABCRule.toABCRule] using hW
    subst hW'
    -- party-list is preserved by the extension (dummy party is disjoint)
    have hpl_ext : (extend_instance k inst).is_party_list := by
      classical
      let embC : Fin (k + 1) ↪ Fin (k + 2) := ⟨embed_candidate k, embed_candidate_injective k⟩
      intro v₁ _ v₂ _
      by_cases hlt₁ : v₁.val < k
      · by_cases hlt₂ : v₂.val < k
        · let a1 : Fin k := ⟨v₁.val, hlt₁⟩
          let a2 : Fin k := ⟨v₂.val, hlt₂⟩
          have happ1 :
              (extend_instance k inst).approves v₁ = (inst.approves a1).map embC := by
            simpa [extend_instance, hlt₁, a1, embC]
          have happ2 :
              (extend_instance k inst).approves v₂ = (inst.approves a2).map embC := by
            simpa [extend_instance, hlt₂, a2, embC]
          rcases hpl a1 (by simp) a2 (by simp) with ha | ha
          · left
            simpa [happ1, happ2, ha]
          · right
            have hdisj_map : Disjoint ((inst.approves a1).map embC) ((inst.approves a2).map embC) :=
              (Finset.disjoint_map (s := inst.approves a1) (t := inst.approves a2) embC).2 ha
            simpa [happ1, happ2] using hdisj_map
        · right
          let a1 : Fin k := ⟨v₁.val, hlt₁⟩
          have happ1 :
              (extend_instance k inst).approves v₁ = (inst.approves a1).map embC := by
            simpa [extend_instance, hlt₁, a1, embC]
          have happD :
              (extend_instance k inst).approves v₂ = {dummy_candidate k} := by
            simp [extend_instance, hlt₂]
          have hdummy : dummy_candidate k ∉ (inst.approves a1).map embC := by
            intro hx
            rcases Finset.mem_map.1 hx with ⟨c0, _, hEq⟩
            apply dummy_not_embedded k c0
            change embed_candidate k c0 = dummy_candidate k
            exact hEq
          simpa [happ1, happD] using (Finset.disjoint_singleton_right.2 hdummy)
      · by_cases hlt₂ : v₂.val < k
        · right
          let a2 : Fin k := ⟨v₂.val, hlt₂⟩
          have happ2 :
              (extend_instance k inst).approves v₂ = (inst.approves a2).map embC := by
            simpa [extend_instance, hlt₂, a2, embC]
          have happD :
              (extend_instance k inst).approves v₁ = {dummy_candidate k} := by
            simp [extend_instance, hlt₁]
          have hdummy : dummy_candidate k ∉ (inst.approves a2).map embC := by
            intro hx
            rcases Finset.mem_map.1 hx with ⟨c0, _, hEq⟩
            apply dummy_not_embedded k c0
            change embed_candidate k c0 = dummy_candidate k
            exact hEq
          simpa [happ2, happD] using (Finset.disjoint_singleton_left.2 hdummy)
        · left
          simp [extend_instance, hlt₁, hlt₂]
    -- candidate lifts to extended candidates
    have hcand_ext :
        embed_candidate k cand ∈ (extend_instance k inst).candidates := by
      simp [ABCInstance.candidates]
    -- quota lifts: if a*k ≥ n then a*(k+1) ≥ n+1 (since a>0)
    have hquota_ext :
        (extend_instance k inst).singleton_party_size (embed_candidate k cand) * (k + 1) ≥
          (extend_instance k inst).voters.card := by
      classical
      let embV : Fin k ↪ Fin (k + 1) := ⟨embed_voter k, embed_voter_injective k⟩
      let embC : Fin (k + 1) ↪ Fin (k + 2) := ⟨embed_candidate k, embed_candidate_injective k⟩

      have hvoters_card :
          (extend_instance k inst).voters.card = inst.voters.card + 1 := by
        simp [ABCInstance.voters]

      have hsingle_party :
          (extend_instance k inst).singleton_party (embed_candidate k cand) =
            (inst.singleton_party cand).map embV := by
        ext v
        constructor
        · intro hv
          have hvapp : (extend_instance k inst).approves v = {embed_candidate k cand} :=
            (Finset.mem_filter.1 hv).2
          by_cases hlt : v.val < k
          · let v0 : Fin k := ⟨v.val, hlt⟩
            have hmap :
                (inst.approves v0).map embC = {embed_candidate k cand} := by
              simpa [extend_instance, hlt, v0, embC] using hvapp
            have happ_eq : inst.approves v0 = {cand} := by
              ext y
              constructor
              · intro hy
                have hy' : embC y ∈ (inst.approves v0).map embC :=
                  Finset.mem_map.2 ⟨y, hy, rfl⟩
                have hy'' : embC y ∈ ({embed_candidate k cand} : Finset (Fin (k + 2))) := by
                  simpa [hmap] using hy'
                have hyEq : embC y = embC cand := by
                  have hyEq' : embC y = embed_candidate k cand := by
                    simpa using (Finset.mem_singleton.1 hy'')
                  simpa [embC] using hyEq'
                have : y = cand := embC.injective hyEq
                simpa [this]
              · intro hy
                have hyEq : y = cand := by
                  simpa using (Finset.mem_singleton.1 hy)
                subst y
                have : embed_candidate k cand ∈ (inst.approves v0).map embC := by
                  simpa [hmap] using (Finset.mem_singleton_self (embed_candidate k cand))
                rcases Finset.mem_map.1 this with ⟨c0, hc0, hcEq⟩
                have : c0 = cand := embC.injective (by simpa [embC] using hcEq)
                subst this
                simpa using hc0
            have hv0 : v0 ∈ inst.voters := by simp [ABCInstance.voters]
            have hsing : v0 ∈ inst.singleton_party cand := by
              simp [ABCInstance.singleton_party, hv0, happ_eq]
            have hvEq : embed_voter k v0 = v := by
              apply Fin.ext
              simp [v0, embed_voter]
            exact Finset.mem_map.2 ⟨v0, hsing, hvEq⟩
          · have hmem :
              dummy_candidate k ∈ ({embed_candidate k cand} : Finset (Fin (k + 2))) := by
              have happ_dummy : (extend_instance k inst).approves v = {dummy_candidate k} := by
                simp [extend_instance, hlt]
              have hset : ({dummy_candidate k} : Finset (Fin (k + 2))) = {embed_candidate k cand} := by
                simpa [happ_dummy] using hvapp
              have : dummy_candidate k ∈ ({dummy_candidate k} : Finset (Fin (k + 2))) := by
                simp
              simpa [hset] using this
            have hEq : dummy_candidate k = embed_candidate k cand := by
              simpa using (Finset.mem_singleton.1 hmem)
            exact (dummy_not_embedded k cand hEq.symm).elim
        · intro hv
          rcases Finset.mem_map.1 hv with ⟨v0, hv0, rfl⟩
          have hvv : embed_voter k v0 ∈ (extend_instance k inst).voters := by
            simp [ABCInstance.voters]
          have hvapp0 : inst.approves v0 = {cand} := (Finset.mem_filter.1 hv0).2
          have hlt : (embed_voter k v0).val < k := by
            simpa [embed_voter] using v0.isLt
          have hvEq : (⟨(embed_voter k v0).val, hlt⟩ : Fin k) = v0 := by
            apply Fin.ext
            simp [embed_voter]
          have hvapp :
              (extend_instance k inst).approves (embed_voter k v0) = {embed_candidate k cand} := by
            simpa [extend_instance, hlt, embC, hvEq, hvapp0] using
              (Finset.map_singleton embC cand)
          exact Finset.mem_filter.2 ⟨hvv, hvapp⟩

      have hsingle :
          (extend_instance k inst).singleton_party_size (embed_candidate k cand) =
            inst.singleton_party_size cand := by
        calc
          (extend_instance k inst).singleton_party_size (embed_candidate k cand)
              = ((extend_instance k inst).singleton_party (embed_candidate k cand)).card := by rfl
          _ = ((inst.singleton_party cand).map embV).card := by simpa [hsingle_party]
          _ = (inst.singleton_party cand).card := by
              simpa using (Finset.card_map (s := inst.singleton_party cand) embV)
          _ = inst.singleton_party_size cand := by rfl

      have ha_pos : 1 ≤ inst.singleton_party_size cand := by
        have hk_pos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) _hk
        have hnpos : 0 < inst.voters.card := by
          simpa [ABCInstance.voters] using hk_pos
        have : inst.singleton_party_size cand ≠ 0 := by
          intro h0
          have : inst.voters.card = 0 := by
            apply Nat.eq_zero_of_le_zero
            simpa [h0] using hquota
          exact (Nat.ne_of_gt hnpos) this
        exact Nat.succ_le_iff.2 (Nat.pos_of_ne_zero this)

      have hquota' : inst.singleton_party_size cand * (k + 1) ≥ inst.voters.card + 1 := by
        -- `a*(k+1) = a*k + a`
        have : inst.singleton_party_size cand * (k + 1) =
            inst.singleton_party_size cand * k + inst.singleton_party_size cand := by
          simpa [Nat.mul_succ]
        rw [this]
        exact add_le_add hquota ha_pos

      simpa [hvoters_card, hsingle] using hquota'
    have hc_ext :
        embed_candidate k cand ∈ f.resolute_committee (extend_instance k inst) hres :=
      ABCRule.resolute_proportionality (f := f) (hres := hres) (hprop := hprop)
        (inst := extend_instance k inst) (c := embed_candidate k cand)
        hpl_ext hcand_ext hquota_ext
    exact (mem_project_committee_iff (k := k)
      (W := f.resolute_committee (extend_instance k inst) hres) (c := cand)).2 hc_ext
  · -- strategyproofness on plentiful instances
    intro inst inst' i hpl hpl' hi hvar hsub hres' hgain
    -- lift to extended instances and contradict `hsp`
    let embV : Fin k ↪ Fin (k + 1) := ⟨embed_voter k, embed_voter_injective k⟩
    let embC : Fin (k + 1) ↪ Fin (k + 2) := ⟨embed_candidate k, embed_candidate_injective k⟩
    let extInst := extend_instance k inst
    let extInst' := extend_instance k inst'
    have hpl_ext : extInst.plentiful := plentiful_extend_instance (k := k) inst hpl
    have hpl'_ext : extInst'.plentiful := plentiful_extend_instance (k := k) inst' hpl'
    have hi_ext : embV i ∈ extInst.voters := by
      simp [extInst, ABCInstance.voters]
    have hvar_ext : extInst.is_i_variant extInst' (embV i) := by
      rcases hvar with ⟨hv, hc, ha⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [extInst, extInst', extend_instance, hv]
      · simp [extInst, extInst', extend_instance, hc]
      · intro v _hvv hne
        by_cases hlt : v.val < k
        · let v0 : Fin k := ⟨v.val, hlt⟩
          have hne0 : v0 ≠ i := by
            intro hEq
            apply hne
            have hv_val : v.val = i.val := by
              simpa [v0] using congrArg Fin.val hEq
            apply Fin.ext
            simpa [embV, embed_voter] using hv_val
          have ha0 : inst.approves v0 = inst'.approves v0 := ha v0 (by simp) hne0
          simp [extInst, extInst', extend_instance, hlt, v0, ha0]
        · simp [extInst, extInst', extend_instance, hlt]
    have hsub_ext :
        extInst'.approves (embV i) ⊂ extInst.approves (embV i) := by
      have hlt : (embV i).val < k := by simpa [embV, embed_voter] using i.isLt
      have hvEq : (⟨(embV i).val, hlt⟩ : Fin k) = i := by
        apply Fin.ext
        simp [embV, embed_voter]
      have happ : extInst.approves (embV i) = (inst.approves i).map embC := by
        simpa [extInst, extend_instance, hlt, embC, hvEq]
      have happ' : extInst'.approves (embV i) = (inst'.approves i).map embC := by
        simpa [extInst', extend_instance, hlt, embC, hvEq]
      simpa [happ, happ'] using (Finset.map_ssubset_map (f := embC)).2 hsub

    have hcomm_inst :
        f'.resolute_committee inst hres' =
          project_committee k (f.resolute_committee extInst hres) := by
      have hmem :
          project_committee k (f.resolute_committee extInst hres) ∈ f' inst := by
        simp [f', induced_rule, ResoluteABCRule.toABCRule, extInst]
      exact ((ABCRule.mem_resolute_iff (f := f') (inst := inst) (hres := hres')
        (W := project_committee k (f.resolute_committee extInst hres))).1 hmem).symm
    have hcomm_inst' :
        f'.resolute_committee inst' hres' =
          project_committee k (f.resolute_committee extInst' hres) := by
      have hmem :
          project_committee k (f.resolute_committee extInst' hres) ∈ f' inst' := by
        simp [f', induced_rule, ResoluteABCRule.toABCRule, extInst']
      exact ((ABCRule.mem_resolute_iff (f := f') (inst := inst') (hres := hres')
        (W := project_committee k (f.resolute_committee extInst' hres))).1 hmem).symm

    have hgain_ss :
        (f'.resolute_committee inst hres' ∩ inst.approves i) ⊂
          (f'.resolute_committee inst' hres' ∩ inst.approves i) := by
      simpa using hgain
    have hgain_map :
        ((f'.resolute_committee inst hres' ∩ inst.approves i).map embC) ⊂
          ((f'.resolute_committee inst' hres' ∩ inst.approves i).map embC) :=
      (Finset.map_ssubset_map (f := embC)).2 hgain_ss

    have hdummy_not :
        dummy_candidate k ∉ (inst.approves i).map embC := by
      intro hx
      rcases Finset.mem_map.1 hx with ⟨c0, _, hEq⟩
      exact dummy_not_embedded k c0 (by simpa [embC] using hEq)

    have happ :
        extInst.approves (embV i) = (inst.approves i).map embC := by
      have hlt : (embV i).val < k := by simpa [embV, embed_voter] using i.isLt
      have hvEq : (⟨(embV i).val, hlt⟩ : Fin k) = i := by
        apply Fin.ext
        simp [embV, embed_voter]
      simpa [extInst, extend_instance, hlt, embC, hvEq]

    have hgain_core :
        (f.resolute_committee extInst hres ∩ extInst.approves (embV i)) ⊂
          (f.resolute_committee extInst' hres ∩ extInst.approves (embV i)) := by
      have hgain_map' :
          (project_committee k (f.resolute_committee extInst hres) ∩ inst.approves i).map embC ⊂
            (project_committee k (f.resolute_committee extInst' hres) ∩ inst.approves i).map embC := by
        simpa [hcomm_inst, hcomm_inst'] using hgain_map
      have hgain_erase :
          ((f.resolute_committee extInst hres).erase (dummy_candidate k) ∩ (inst.approves i).map embC) ⊂
            ((f.resolute_committee extInst' hres).erase (dummy_candidate k) ∩ (inst.approves i).map embC) := by
        simpa [Finset.map_inter, embC,
          map_project_committee_eq_erase_dummy (k := k) (W := f.resolute_committee extInst hres),
          map_project_committee_eq_erase_dummy (k := k) (W := f.resolute_committee extInst' hres)]
          using hgain_map'
      -- remove the dummy erase inside the intersections (dummy not approved by i)
      have hleft :
          (f.resolute_committee extInst hres).erase (dummy_candidate k) ∩ (inst.approves i).map embC =
            f.resolute_committee extInst hres ∩ (inst.approves i).map embC := by
        calc
          (f.resolute_committee extInst hres).erase (dummy_candidate k) ∩ (inst.approves i).map embC
              = (f.resolute_committee extInst hres ∩ (inst.approves i).map embC).erase (dummy_candidate k) := by
                  simpa [Finset.erase_inter]
          _ = f.resolute_committee extInst hres ∩ (inst.approves i).map embC := by
              apply Finset.erase_eq_of_notMem
              intro hx
              exact hdummy_not ((Finset.mem_inter.mp hx).2)
      have hright :
          (f.resolute_committee extInst' hres).erase (dummy_candidate k) ∩ (inst.approves i).map embC =
            f.resolute_committee extInst' hres ∩ (inst.approves i).map embC := by
        calc
          (f.resolute_committee extInst' hres).erase (dummy_candidate k) ∩ (inst.approves i).map embC
              = (f.resolute_committee extInst' hres ∩ (inst.approves i).map embC).erase (dummy_candidate k) := by
                  simpa [Finset.erase_inter]
          _ = f.resolute_committee extInst' hres ∩ (inst.approves i).map embC := by
              apply Finset.erase_eq_of_notMem
              intro hx
              exact hdummy_not ((Finset.mem_inter.mp hx).2)
      -- finish
      have hgain_core' :
          (f.resolute_committee extInst hres ∩ (inst.approves i).map embC) ⊂
            (f.resolute_committee extInst' hres ∩ (inst.approves i).map embC) := by
        simpa [hleft, hright] using hgain_erase
      simpa [happ] using hgain_core'

    have hgain_f :
        (f.resolute_committee extInst' hres ∩ extInst.approves (embV i)) ⊃
          (f.resolute_committee extInst hres ∩ extInst.approves (embV i)) := by
      simpa using hgain_core

    exact hsp extInst extInst' (embV i) hpl_ext hpl'_ext hi_ext hvar_ext hsub_ext hres hgain_f

end Peters.InductionK
