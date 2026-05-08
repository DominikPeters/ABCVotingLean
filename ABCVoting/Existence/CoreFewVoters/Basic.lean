import ABCVoting.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Real.Basic

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-!
Basic local infrastructure for the few-voters core-existence development.

Fractional committees are real-valued, because fractional core existence may
produce irrational weights. Budgets are rational, because the voter-type
compression and the bridge to the existing unweighted core use rational
coalitional budgets.
-/

/-- A real-valued fractional committee over candidates. -/
abbrev FractionalCommittee (C : Type*) := C → ℝ

/-- Rational individual budgets summing to the target committee size. -/
structure Budget (V : Type*) [Fintype V] (k : ℕ) where
  amount : V → ℚ
  nonneg : ∀ i, 0 ≤ amount i
  sum_amount : ∑ i : V, amount i = (k : ℚ)

namespace Budget

/-- Total rational budget of a coalition. -/
noncomputable def sum {V : Type*} [Fintype V] {k : ℕ}
    (b : Budget V k) (S : Finset V) : ℚ :=
  ∑ i ∈ S, b.amount i

lemma sum_nonneg {V : Type*} [Fintype V] {k : ℕ}
    (b : Budget V k) (S : Finset V) : 0 ≤ b.sum S := by
  simpa [Budget.sum] using
    Finset.sum_nonneg (s := S) (f := fun i => b.amount i) (fun i _ => b.nonneg i)

end Budget

/-- Fractional utility of voter `i` from a real-valued candidate committee. -/
noncomputable def fractionalUtility
    (inst : ABCInstance V C k) (x : FractionalCommittee C) (i : V) : ℝ :=
  ∑ c ∈ inst.candidates, if c ∈ inst.approves i then x c else 0

/-- Integer utility lower bound obtained by flooring fractional utilities. -/
noncomputable def floorUtility
    (inst : ABCInstance V C k) (x : FractionalCommittee C) : V → ℤ :=
  fun i => ⌊fractionalUtility inst x i⌋

/--
Total fractional feasibility for the grand coalition, using actual candidates.
Candidate weights are constrained to `[0,1]` on the candidate set.
-/
def IsFractionalFeasibleTotal
    (inst : ABCInstance V C k) (x : FractionalCommittee C) : Prop :=
  (∀ c ∈ inst.candidates, 0 ≤ x c ∧ x c ≤ 1) ∧
  ∑ c ∈ inst.candidates, x c ≤ (k : ℝ)

/-- The approval-pattern type of a candidate. -/
def candidateType (inst : ABCInstance V C k) (c : C) : Finset V :=
  inst.voters.filter fun i => c ∈ inst.approves i

/-- Candidates with exactly approval-pattern `R`. -/
def candidatesOfType (inst : ABCInstance V C k) (R : Finset V) : Finset C :=
  inst.candidates.filter fun c => candidateType inst c = R

/-- Supply of candidates with approval-pattern `R`. -/
def supply (inst : ABCInstance V C k) (R : Finset V) : ℕ :=
  (candidatesOfType inst R).card

/-- A real-valued fractional committee over candidate approval-pattern types. -/
abbrev TypeFractionalCommittee (V : Type*) [Fintype V] [DecidableEq V] := Finset V → ℝ

/-- An integral committee over candidate approval-pattern types. -/
abbrev TypeCommittee (V : Type*) [Fintype V] [DecidableEq V] := Finset V → ℕ

/-- Convert candidate weights to approval-pattern weights. -/
noncomputable def toTypeFractional
    (inst : ABCInstance V C k) (x : FractionalCommittee C) :
    TypeFractionalCommittee V :=
  fun R => ∑ c ∈ candidatesOfType inst R, x c

/-- Fractional utility from approval-pattern weights. -/
noncomputable def typeFractionalUtility
    (x : TypeFractionalCommittee V) (i : V) : ℝ :=
  ∑ R : Finset V, if i ∈ R then x R else 0

/-- Integral utility from approval-pattern counts. -/
noncomputable def typeCommitteeUtility
    (z : TypeCommittee V) (i : V) : ℕ :=
  ∑ R : Finset V, if i ∈ R then z R else 0

/-- Total size of a type-count committee. -/
noncomputable def typeCommitteeSize (z : TypeCommittee V) : ℕ :=
  ∑ R : Finset V, z R

/-- Type-count committee respects the available supply of each approval pattern. -/
def typeCommitteeWithinSupply
    (inst : ABCInstance V C k) (z : TypeCommittee V) : Prop :=
  ∀ R : Finset V, z R ≤ supply inst R

/-- Type-level fractional feasibility for the grand coalition. -/
def IsTypeFractionalFeasibleTotal
    (inst : ABCInstance V C k) (x : TypeFractionalCommittee V) : Prop :=
  (∀ R : Finset V, 0 ≤ x R ∧ x R ≤ (supply inst R : ℝ)) ∧
  ∑ R : Finset V, x R ≤ (k : ℝ)

lemma fractionalUtility_toTypeFractional
    (inst : ABCInstance V C k) (x : FractionalCommittee C) (i : V) :
    typeFractionalUtility (toTypeFractional inst x) i =
      fractionalUtility inst x i := by
  classical
  unfold typeFractionalUtility toTypeFractional fractionalUtility candidatesOfType candidateType
  simp_rw [Finset.sum_filter]
  calc
    (∑ R : Finset V,
        if i ∈ R then
          ∑ c ∈ inst.candidates,
            if ({j ∈ inst.voters | c ∈ inst.approves j} : Finset V) = R then x c else 0
        else 0)
        = ∑ R : Finset V, ∑ c ∈ inst.candidates,
            (if i ∈ R then
              if ({j ∈ inst.voters | c ∈ inst.approves j} : Finset V) = R then x c else 0
            else 0 : ℝ) := by
          apply Finset.sum_congr rfl
          intro R _hR
          by_cases hiR : i ∈ R <;> simp [hiR]
    _ = ∑ c ∈ inst.candidates, ∑ R : Finset V,
            (if i ∈ R then
              if ({j ∈ inst.voters | c ∈ inst.approves j} : Finset V) = R then x c else 0
            else 0 : ℝ) := by
          rw [Finset.sum_comm]
    _ = ∑ c ∈ inst.candidates, if c ∈ inst.approves i then x c else 0 := by
          apply Finset.sum_congr rfl
          intro c _hc
          rw [Finset.sum_eq_single ({j ∈ inst.voters | c ∈ inst.approves j} : Finset V)]
          · simp
          · intro R _hR hne
            by_cases h :
                ({j ∈ inst.voters | c ∈ inst.approves j} : Finset V) = R
            · exact False.elim (hne h.symm)
            · by_cases hiR : i ∈ R
              · simp [hiR]
                intro hEq
                have hEq' : ({j ∈ inst.voters | c ∈ inst.approves j} : Finset V) = R := by
                  rw [← hEq]
                  ext j
                  simp
                exact False.elim (h hEq')
              · simp [hiR]
          · intro hnot
            simp at hnot

lemma toTypeFractional_feasible
    (inst : ABCInstance V C k) (x : FractionalCommittee C)
    (hx : IsFractionalFeasibleTotal inst x) :
    IsTypeFractionalFeasibleTotal inst (toTypeFractional inst x) := by
  rcases hx with ⟨hbounds, hsum⟩
  refine ⟨?_, ?_⟩
  · intro R
    constructor
    · unfold toTypeFractional
      exact Finset.sum_nonneg fun c hc =>
        (hbounds c (by
          simpa [candidatesOfType] using (Finset.mem_filter.mp hc).1)).1
    · unfold toTypeFractional supply
      have hle : ∑ c ∈ candidatesOfType inst R, x c ≤
          ∑ c ∈ candidatesOfType inst R, (1 : ℝ) := by
        exact Finset.sum_le_sum fun c hc =>
          (hbounds c (by
            simpa [candidatesOfType] using (Finset.mem_filter.mp hc).1)).2
      simpa using hle
  · have hsum_types :
        (∑ R : Finset V, toTypeFractional inst x R) = ∑ c ∈ inst.candidates, x c := by
      unfold toTypeFractional candidatesOfType candidateType
      simp_rw [Finset.sum_filter]
      calc
        (∑ R : Finset V, ∑ c ∈ inst.candidates,
            if ({i ∈ inst.voters | c ∈ inst.approves i} : Finset V) = R then x c else 0)
            = ∑ c ∈ inst.candidates, ∑ R : Finset V,
                (if ({i ∈ inst.voters | c ∈ inst.approves i} : Finset V) = R then
                  x c else 0 : ℝ) := by
              rw [Finset.sum_comm]
        _ = ∑ c ∈ inst.candidates, x c := by
              apply Finset.sum_congr rfl
              intro c _hc
              rw [Finset.sum_eq_single ({i ∈ inst.voters | c ∈ inst.approves i} : Finset V)]
              · simp
              · intro R _hR hne
                by_cases h :
                    ({i ∈ inst.voters | c ∈ inst.approves i} : Finset V) = R
                · exact False.elim (hne h.symm)
                · exact if_neg h
              · intro hnot
                simp at hnot
    exact hsum_types.trans_le hsum

theorem exists_committee_of_type_counts
    (inst : ABCInstance V C k) (z : TypeCommittee V)
    (hcap : typeCommitteeWithinSupply inst z) :
    ∃ W : Finset C,
      W ⊆ inst.candidates ∧
      (∀ R : Finset V,
        (W.filter fun c => candidateType inst c = R).card = z R) := by
  classical
  choose f hf_sub hf_card using fun R : Finset V =>
    Finset.exists_subset_card_eq (hcap R)
  refine ⟨Finset.univ.biUnion f, ?_, ?_⟩
  · intro c hc
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨R, hcR⟩
    exact (Finset.mem_filter.mp (hf_sub R hcR)).1
  · intro R
    have hfilter : (Finset.univ.biUnion f).filter (fun c => candidateType inst c = R) = f R := by
      ext c
      constructor
      · intro hc
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hc
        rcases hc with ⟨⟨R', hcR'⟩, htype⟩
        have htype' : candidateType inst c = R' :=
          (Finset.mem_filter.mp (hf_sub R' hcR')).2
        have hRR' : R' = R := by
          rw [← htype', htype]
        simpa [hRR'] using hcR'
      · intro hc
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨⟨R, hc⟩, (Finset.mem_filter.mp (hf_sub R hc)).2⟩
    rw [hfilter, hf_card]

/-- Approval sets occurring in the profile. -/
def approvalSets (inst : ABCInstance V C k) : Finset (Finset C) :=
  inst.voters.image inst.approves

/-- The profile has at most `r` distinct approval sets. -/
def HasAtMostApprovalSets (inst : ABCInstance V C k) (r : ℕ) : Prop :=
  (approvalSets inst).card ≤ r

/-- Voter type represented by an occurring approval set. -/
def ApprovalSetType (inst : ABCInstance V C k) :=
  {A : Finset C // A ∈ approvalSets inst}

noncomputable instance approvalSetTypeFintype
    (inst : ABCInstance V C k) : Fintype (ApprovalSetType inst) := by
  dsimp [ApprovalSetType]
  infer_instance

instance approvalSetTypeDecidableEq
    (inst : ABCInstance V C k) : DecidableEq (ApprovalSetType inst) := by
  dsimp [ApprovalSetType]
  infer_instance

/-- Original voters whose approval set is `A`. -/
def votersWithApprovalSet (inst : ABCInstance V C k) (A : Finset C) : Finset V :=
  inst.voters.filter fun i => inst.approves i = A

end ABCVoting.Existence.CoreFewVoters
