import ABCVoting.Existence.CoreFewVoters.Integralizable
import Mathlib.LinearAlgebra.Dimension.Finite

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-!
Type-level normality for the few-voters theorem.

This is the Lean-facing formulation of the affine-monoid normality theorem from
`papers/corefewvoters.tex`: for at most five voter types, every integral utility
lower bound that is feasible by a fractional type committee is feasible by an
integral type committee.
-/

/-- Approval-pattern types with positive supply. -/
def availableTypes (inst : ABCInstance V C k) : Finset (Finset V) :=
  Finset.univ.filter fun R => 0 < supply inst R

/-- Number of available approval-pattern types. -/
def availableTypeCount (inst : ABCInstance V C k) : ℕ :=
  (availableTypes inst).card

/-- Number of available approval-pattern types containing voter `i`. -/
def voterTypeDegree (inst : ABCInstance V C k) (i : V) : ℕ :=
  ((availableTypes inst).filter fun R => i ∈ R).card

/-- The same approval instance with committee size lowered by one. -/
def decrementCommitteeSizeInstance (inst : ABCInstance V C k) (hk : 2 ≤ k) :
    ABCInstance V C (k - 1) where
  approves := inst.approves
  k_pos := by omega
  k_le_m := by
    have hkm := inst.k_le_m
    omega

/-- The instance obtained by deleting one concrete candidate and lowering `k` by one. -/
def removeCandidateInstance (inst : ABCInstance V C k) (hk : 2 ≤ k) (cstar : C) :
    ABCInstance V {c : C // c ≠ cstar} (k - 1) where
  approves := fun i =>
    ((inst.approves i).filter fun c => c ≠ cstar).attach.image fun c =>
      (⟨c.1, by exact (Finset.mem_filter.mp c.2).2⟩ : {c : C // c ≠ cstar})
  k_pos := by omega
  k_le_m := by
    have hkm := inst.k_le_m
    have hcard : Fintype.card {c : C // c ≠ cstar} = Fintype.card C - 1 := by
      rw [Fintype.card_subtype_compl]
      simp
    rw [hcard]
    omega

/-- Delete one concrete candidate while keeping the committee size unchanged. -/
def deleteCandidateInstance (inst : ABCInstance V C k) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1) :
    ABCInstance V {c : C // c ≠ cstar} k where
  approves := fun i =>
    ((inst.approves i).filter fun c => c ≠ cstar).attach.image fun c =>
      (⟨c.1, by exact (Finset.mem_filter.mp c.2).2⟩ : {c : C // c ≠ cstar})
  k_pos := inst.k_pos
  k_le_m := by
    have hcard : Fintype.card {c : C // c ≠ cstar} = Fintype.card C - 1 := by
      rw [Fintype.card_subtype_compl]
      simp
    rw [hcard]
    exact hkcard

/-- Delete one voter while keeping candidates and committee size unchanged. -/
def deleteVoterInstance (inst : ABCInstance V C k) (i0 : V) :
    ABCInstance {i : V // i ≠ i0} C k where
  approves := fun i => inst.approves i.1
  k_pos := inst.k_pos
  k_le_m := inst.k_le_m

lemma card_deleteVoter_lt (i0 : V) :
    Fintype.card {i : V // i ≠ i0} < Fintype.card V := by
  have hcard : Fintype.card {i : V // i ≠ i0} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [hcard]
  exact Nat.sub_one_lt (ne_of_gt (Fintype.card_pos_iff.mpr ⟨i0⟩))

/-- Project a candidate type to the remaining voters after deleting `i0`. -/
def deleteVoterType (i0 : V) (R : Finset V) : Finset {i : V // i ≠ i0} :=
  R.subtype fun i => i ≠ i0

/-- Project type weights to the remaining voters after deleting `i0`. -/
noncomputable def deleteVoterTypeFractional
    (i0 : V) (x : TypeFractionalCommittee V) :
    TypeFractionalCommittee {i : V // i ≠ i0} :=
  fun R' => ∑ R : Finset V, if deleteVoterType i0 R = R' then x R else 0

omit [Fintype V] in
@[simp] lemma mem_deleteVoterType
    (i0 : V) (R : Finset V) (i : {i : V // i ≠ i0}) :
    i ∈ deleteVoterType i0 R ↔ i.1 ∈ R := by
  simp [deleteVoterType]

lemma typeFractionalUtility_deleteVoterTypeFractional
    (i0 : V) (x : TypeFractionalCommittee V) (i : {i : V // i ≠ i0}) :
    typeFractionalUtility (deleteVoterTypeFractional i0 x) i =
      typeFractionalUtility x i.1 := by
  classical
  unfold typeFractionalUtility deleteVoterTypeFractional
  calc
    (∑ R' : Finset {i : V // i ≠ i0},
        if i ∈ R' then
          ∑ R : Finset V, if deleteVoterType i0 R = R' then x R else 0
        else 0)
        =
      ∑ R' : Finset {i : V // i ≠ i0}, ∑ R : Finset V,
        if i ∈ R' then (if deleteVoterType i0 R = R' then x R else 0) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro R' hR'
        by_cases hiR' : i ∈ R'
        · simp [hiR']
        · simp [hiR']
    _ =
      ∑ R : Finset V, ∑ R' : Finset {i : V // i ≠ i0},
        if i ∈ R' then (if deleteVoterType i0 R = R' then x R else 0) else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ R : Finset V, if i.1 ∈ R then x R else 0 := by
        refine Finset.sum_congr rfl ?_
        intro R hR
        by_cases hiR : i.1 ∈ R
        · have hi_proj : i ∈ deleteVoterType i0 R := by
            simpa using hiR
          rw [Finset.sum_eq_single (deleteVoterType i0 R)]
          · simp [hi_proj, hiR]
          · intro R' hR' hne
            by_cases hmem : i ∈ R'
            · simp [hmem, hne.symm]
            · simp [hmem]
          · intro hnot
            exact False.elim (hnot (by simp))
        · rw [Finset.sum_eq_zero]
          · simp [hiR]
          · intro R' hR'
            by_cases hmem : i ∈ R'
            · have hne : deleteVoterType i0 R ≠ R' := by
                intro hEq
                have hmem_del : i ∈ deleteVoterType i0 R := by
                  simpa [hEq] using hmem
                have : i.1 ∈ R := by
                  simpa using hmem_del
                exact hiR this
              simp [hmem, hne]
            · simp [hmem]

lemma sum_deleteVoterTypeFractional
    (i0 : V) (x : TypeFractionalCommittee V) :
    (∑ R' : Finset {i : V // i ≠ i0}, deleteVoterTypeFractional i0 x R') =
      ∑ R : Finset V, x R := by
  classical
  unfold deleteVoterTypeFractional
  calc
    (∑ R' : Finset {i : V // i ≠ i0}, ∑ R : Finset V,
        if deleteVoterType i0 R = R' then x R else 0)
        =
      ∑ R : Finset V, ∑ R' : Finset {i : V // i ≠ i0},
        if deleteVoterType i0 R = R' then x R else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ R : Finset V, x R := by
        refine Finset.sum_congr rfl ?_
        intro R hR
        rw [Finset.sum_eq_single (deleteVoterType i0 R)]
        · simp
        · intro R' hR' hne
          simp [hne.symm]
        · intro hnot
          exact False.elim (hnot (by simp))

lemma candidateType_deleteVoterInstance
    (inst : ABCInstance V C k) (i0 : V) (c : C) :
    candidateType (deleteVoterInstance inst i0) c =
      deleteVoterType i0 (candidateType inst c) := by
  ext i
  simp [candidateType, deleteVoterInstance, deleteVoterType]

lemma supply_deleteVoterInstance_eq_sum_filter
    (inst : ABCInstance V C k) (i0 : V) (R' : Finset {i : V // i ≠ i0}) :
    supply (deleteVoterInstance inst i0) R' =
      ∑ R ∈ (Finset.univ.filter fun R : Finset V => deleteVoterType i0 R = R'),
        supply inst R := by
  classical
  unfold supply candidatesOfType
  simp only [ABCInstance.candidates]
  trans ((Finset.univ.filter fun c : C =>
      candidateType inst c ∈
        (Finset.univ.filter fun R : Finset V => deleteVoterType i0 R = R')).card)
  · congr 1
    ext c
    simp [candidateType_deleteVoterInstance]
  · symm
    rw [Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset C))
      (t := (Finset.univ.filter fun R : Finset V => deleteVoterType i0 R = R'))
      (g := candidateType inst)]

lemma deleteVoterTypeFractional_le_supply
    (inst : ABCInstance V C k) (i0 : V) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (R' : Finset {i : V // i ≠ i0}) :
    deleteVoterTypeFractional i0 x R' ≤
      (supply (deleteVoterInstance inst i0) R' : ℝ) := by
  classical
  have hleft :
      deleteVoterTypeFractional i0 x R' =
        ∑ R ∈ (Finset.univ.filter fun R : Finset V => deleteVoterType i0 R = R'), x R := by
    unfold deleteVoterTypeFractional
    rw [Finset.sum_filter]
  have hsupply :
      (supply (deleteVoterInstance inst i0) R' : ℝ) =
        ∑ R ∈ (Finset.univ.filter fun R : Finset V => deleteVoterType i0 R = R'),
          (supply inst R : ℝ) := by
    exact_mod_cast supply_deleteVoterInstance_eq_sum_filter inst i0 R'
  rw [hleft, hsupply]
  exact Finset.sum_le_sum fun R hR => (hxfeas.1 R).2

lemma deleteVoterTypeFractional_nonneg
    (inst : ABCInstance V C k) (i0 : V) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (R' : Finset {i : V // i ≠ i0}) :
    0 ≤ deleteVoterTypeFractional i0 x R' := by
  classical
  unfold deleteVoterTypeFractional
  exact Finset.sum_nonneg fun R hR => by
    by_cases hproj : deleteVoterType i0 R = R'
    · simp [hproj, (hxfeas.1 R).1]
    · simp [hproj]

lemma deleteVoterTypeFractional_feasible
    (inst : ABCInstance V C k) (i0 : V) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x) :
    IsTypeFractionalFeasibleTotal
      (deleteVoterInstance inst i0) (deleteVoterTypeFractional i0 x) := by
  constructor
  · intro R'
    exact ⟨deleteVoterTypeFractional_nonneg inst i0 x hxfeas R',
      deleteVoterTypeFractional_le_supply inst i0 x hxfeas R'⟩
  · rw [sum_deleteVoterTypeFractional]
    exact hxfeas.2

lemma typeFractionallyFeasible_deleteVoterInstance
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V) (i0 : V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) :
    TypeFractionallyFeasibleUtility (deleteVoterInstance inst i0) (fun i => u i.1) := by
  refine ⟨deleteVoterTypeFractional i0 x,
    deleteVoterTypeFractional_feasible inst i0 x hxfeas, ?_⟩
  intro i
  rw [typeFractionalUtility_deleteVoterTypeFractional]
  exact hxu i.1

/-- Restrict the voter type to a decidable predicate on voters. -/
def restrictVoterInstance (inst : ABCInstance V C k) (P : V → Prop) [DecidablePred P] :
    ABCInstance {i : V // P i} C k where
  approves := fun i => inst.approves i.1
  k_pos := inst.k_pos
  k_le_m := inst.k_le_m

/-- Restrict voters to a finset, using the project's `Agenda` subtype instance. -/
def restrictVoterFinsetInstance (inst : ABCInstance V C k) (A : Finset V) :
    ABCInstance (Agenda V A) C k where
  approves := fun i => inst.approves i.1
  k_pos := inst.k_pos
  k_le_m := inst.k_le_m

/-- Project a candidate type to voters satisfying `P`. -/
def restrictVoterType (P : V → Prop) [DecidablePred P] (R : Finset V) :
    Finset {i : V // P i} :=
  R.subtype P

/-- Project type weights to voters satisfying `P`. -/
noncomputable def restrictVoterTypeFractional
    (P : V → Prop) [DecidablePred P] (x : TypeFractionalCommittee V) :
    TypeFractionalCommittee {i : V // P i} :=
  fun R' => ∑ R : Finset V, if restrictVoterType P R = R' then x R else 0

omit [Fintype V] in
@[simp] lemma mem_restrictVoterType
    (P : V → Prop) [DecidablePred P] (R : Finset V) (i : {i : V // P i}) :
    i ∈ restrictVoterType P R ↔ i.1 ∈ R := by
  simp [restrictVoterType]

lemma typeFractionalUtility_restrictVoterTypeFractional
    (P : V → Prop) [DecidablePred P]
    (x : TypeFractionalCommittee V) (i : {i : V // P i}) :
    typeFractionalUtility (restrictVoterTypeFractional P x) i =
      typeFractionalUtility x i.1 := by
  classical
  unfold typeFractionalUtility restrictVoterTypeFractional
  calc
    (∑ R' : Finset {i : V // P i},
        if i ∈ R' then
          ∑ R : Finset V, if restrictVoterType P R = R' then x R else 0
        else 0)
        =
      ∑ R' : Finset {i : V // P i}, ∑ R : Finset V,
        if i ∈ R' then (if restrictVoterType P R = R' then x R else 0) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro R' hR'
        by_cases hiR' : i ∈ R'
        · simp [hiR']
        · simp [hiR']
    _ =
      ∑ R : Finset V, ∑ R' : Finset {i : V // P i},
        if i ∈ R' then (if restrictVoterType P R = R' then x R else 0) else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ R : Finset V, if i.1 ∈ R then x R else 0 := by
        refine Finset.sum_congr rfl ?_
        intro R hR
        by_cases hiR : i.1 ∈ R
        · have hi_proj : i ∈ restrictVoterType P R := by
            simpa using hiR
          rw [Finset.sum_eq_single (restrictVoterType P R)]
          · simp [hi_proj, hiR]
          · intro R' hR' hne
            by_cases hmem : i ∈ R'
            · simp [hmem, hne.symm]
            · simp [hmem]
          · intro hnot
            exact False.elim (hnot (by simp))
        · rw [Finset.sum_eq_zero]
          · simp [hiR]
          · intro R' hR'
            by_cases hmem : i ∈ R'
            · have hne : restrictVoterType P R ≠ R' := by
                intro hEq
                have hmem_res : i ∈ restrictVoterType P R := by
                  simpa [hEq] using hmem
                have : i.1 ∈ R := by
                  simpa using hmem_res
                exact hiR this
              simp [hmem, hne]
            · simp [hmem]

lemma sum_restrictVoterTypeFractional
    (P : V → Prop) [DecidablePred P] (x : TypeFractionalCommittee V) :
    (∑ R' : Finset {i : V // P i}, restrictVoterTypeFractional P x R') =
      ∑ R : Finset V, x R := by
  classical
  unfold restrictVoterTypeFractional
  calc
    (∑ R' : Finset {i : V // P i}, ∑ R : Finset V,
        if restrictVoterType P R = R' then x R else 0)
        =
      ∑ R : Finset V, ∑ R' : Finset {i : V // P i},
        if restrictVoterType P R = R' then x R else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ R : Finset V, x R := by
        refine Finset.sum_congr rfl ?_
        intro R hR
        rw [Finset.sum_eq_single (restrictVoterType P R)]
        · simp
        · intro R' hR' hne
          simp [hne.symm]
        · intro hnot
          exact False.elim (hnot (by simp))

lemma candidateType_restrictVoterInstance
    (inst : ABCInstance V C k) (P : V → Prop) [DecidablePred P] (c : C) :
    candidateType (restrictVoterInstance inst P) c =
      restrictVoterType P (candidateType inst c) := by
  ext i
  simp [candidateType, restrictVoterInstance, restrictVoterType]

lemma supply_restrictVoterInstance_eq_sum_filter
    (inst : ABCInstance V C k) (P : V → Prop) [DecidablePred P]
    (R' : Finset {i : V // P i}) :
    supply (restrictVoterInstance inst P) R' =
      ∑ R ∈ (Finset.univ.filter fun R : Finset V => restrictVoterType P R = R'),
        supply inst R := by
  classical
  unfold supply candidatesOfType
  simp only [ABCInstance.candidates]
  trans ((Finset.univ.filter fun c : C =>
      candidateType inst c ∈
        (Finset.univ.filter fun R : Finset V => restrictVoterType P R = R')).card)
  · congr 1
    ext c
    simp [candidateType_restrictVoterInstance]
  · symm
    rw [Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset C))
      (t := (Finset.univ.filter fun R : Finset V => restrictVoterType P R = R'))
      (g := candidateType inst)]

lemma restrictVoterTypeFractional_le_supply
    (inst : ABCInstance V C k) (P : V → Prop) [DecidablePred P]
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (R' : Finset {i : V // P i}) :
    restrictVoterTypeFractional P x R' ≤
      (supply (restrictVoterInstance inst P) R' : ℝ) := by
  classical
  have hleft :
      restrictVoterTypeFractional P x R' =
        ∑ R ∈ (Finset.univ.filter fun R : Finset V => restrictVoterType P R = R'), x R := by
    unfold restrictVoterTypeFractional
    rw [Finset.sum_filter]
  have hsupply :
      (supply (restrictVoterInstance inst P) R' : ℝ) =
        ∑ R ∈ (Finset.univ.filter fun R : Finset V => restrictVoterType P R = R'),
          (supply inst R : ℝ) := by
    exact_mod_cast supply_restrictVoterInstance_eq_sum_filter inst P R'
  rw [hleft, hsupply]
  exact Finset.sum_le_sum fun R hR => (hxfeas.1 R).2

lemma restrictVoterTypeFractional_nonneg
    (inst : ABCInstance V C k) (P : V → Prop) [DecidablePred P]
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (R' : Finset {i : V // P i}) :
    0 ≤ restrictVoterTypeFractional P x R' := by
  classical
  unfold restrictVoterTypeFractional
  exact Finset.sum_nonneg fun R hR => by
    by_cases hproj : restrictVoterType P R = R'
    · simp [hproj, (hxfeas.1 R).1]
    · simp [hproj]

lemma restrictVoterTypeFractional_feasible
    (inst : ABCInstance V C k) (P : V → Prop) [DecidablePred P]
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x) :
    IsTypeFractionalFeasibleTotal
      (restrictVoterInstance inst P) (restrictVoterTypeFractional P x) := by
  constructor
  · intro R'
    exact ⟨restrictVoterTypeFractional_nonneg inst P x hxfeas R',
      restrictVoterTypeFractional_le_supply inst P x hxfeas R'⟩
  · rw [sum_restrictVoterTypeFractional]
    exact hxfeas.2

lemma typeFractionallyFeasible_restrictVoterInstance
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V) (P : V → Prop) [DecidablePred P]
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) :
    TypeFractionallyFeasibleUtility (restrictVoterInstance inst P) (fun i => u i.1) := by
  refine ⟨restrictVoterTypeFractional P x,
    restrictVoterTypeFractional_feasible inst P x hxfeas, ?_⟩
  intro i
  rw [typeFractionalUtility_restrictVoterTypeFractional]
  exact hxu i.1

/-- Project a candidate type to a finset of voters, using `Agenda` as target. -/
def restrictVoterFinsetType (A : Finset V) (R : Finset V) :
    Finset (Agenda V A) :=
  R.subtype fun i => i ∈ A

/-- Project type weights to a finset of voters, using `Agenda` as target. -/
noncomputable def restrictVoterFinsetTypeFractional
    (A : Finset V) (x : TypeFractionalCommittee V) :
    TypeFractionalCommittee (Agenda V A) :=
  fun R' => ∑ R : Finset V, if restrictVoterFinsetType A R = R' then x R else 0

omit [Fintype V] in
@[simp] lemma mem_restrictVoterFinsetType
    (A : Finset V) (R : Finset V) (i : Agenda V A) :
    i ∈ restrictVoterFinsetType A R ↔ i.1 ∈ R := by
  simp [restrictVoterFinsetType]

lemma typeFractionalUtility_restrictVoterFinsetTypeFractional
    (A : Finset V)
    (x : TypeFractionalCommittee V) (i : Agenda V A) :
    typeFractionalUtility (restrictVoterFinsetTypeFractional A x) i =
      typeFractionalUtility x i.1 := by
  classical
  unfold typeFractionalUtility restrictVoterFinsetTypeFractional
  calc
    (∑ R' : Finset (Agenda V A),
        if i ∈ R' then
          ∑ R : Finset V, if restrictVoterFinsetType A R = R' then x R else 0
        else 0)
        =
      ∑ R' : Finset (Agenda V A), ∑ R : Finset V,
        if i ∈ R' then (if restrictVoterFinsetType A R = R' then x R else 0) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro R' hR'
        by_cases hiR' : i ∈ R'
        · simp [hiR']
        · simp [hiR']
    _ =
      ∑ R : Finset V, ∑ R' : Finset (Agenda V A),
        if i ∈ R' then (if restrictVoterFinsetType A R = R' then x R else 0) else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ R : Finset V, if i.1 ∈ R then x R else 0 := by
        refine Finset.sum_congr rfl ?_
        intro R hR
        by_cases hiR : i.1 ∈ R
        · have hi_proj : i ∈ restrictVoterFinsetType A R := by
            simpa using hiR
          rw [Finset.sum_eq_single (restrictVoterFinsetType A R)]
          · simp [hi_proj, hiR]
          · intro R' hR' hne
            by_cases hmem : i ∈ R'
            · simp [hmem, hne.symm]
            · simp [hmem]
          · intro hnot
            exact False.elim (hnot (by simp))
        · rw [Finset.sum_eq_zero]
          · simp [hiR]
          · intro R' hR'
            by_cases hmem : i ∈ R'
            · have hne : restrictVoterFinsetType A R ≠ R' := by
                intro hEq
                have hmem_res : i ∈ restrictVoterFinsetType A R := by
                  simpa [hEq] using hmem
                have : i.1 ∈ R := by
                  simpa using hmem_res
                exact hiR this
              simp [hmem, hne]
            · simp [hmem]

lemma sum_restrictVoterFinsetTypeFractional
    (A : Finset V) (x : TypeFractionalCommittee V) :
    (∑ R' : Finset (Agenda V A), restrictVoterFinsetTypeFractional A x R') =
      ∑ R : Finset V, x R := by
  classical
  unfold restrictVoterFinsetTypeFractional
  calc
    (∑ R' : Finset (Agenda V A), ∑ R : Finset V,
        if restrictVoterFinsetType A R = R' then x R else 0)
        =
      ∑ R : Finset V, ∑ R' : Finset (Agenda V A),
        if restrictVoterFinsetType A R = R' then x R else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ R : Finset V, x R := by
        refine Finset.sum_congr rfl ?_
        intro R hR
        rw [Finset.sum_eq_single (restrictVoterFinsetType A R)]
        · simp
        · intro R' hR' hne
          simp [hne.symm]
        · intro hnot
          exact False.elim (hnot (by simp))

lemma candidateType_restrictVoterFinsetInstance
    (inst : ABCInstance V C k) (A : Finset V) (c : C) :
    candidateType (restrictVoterFinsetInstance inst A) c =
      restrictVoterFinsetType A (candidateType inst c) := by
  ext i
  simp [candidateType, restrictVoterFinsetInstance, restrictVoterFinsetType]

lemma supply_restrictVoterFinsetInstance_eq_sum_filter
    (inst : ABCInstance V C k) (A : Finset V)
    (R' : Finset (Agenda V A)) :
    supply (restrictVoterFinsetInstance inst A) R' =
      ∑ R ∈ (Finset.univ.filter fun R : Finset V => restrictVoterFinsetType A R = R'),
        supply inst R := by
  classical
  unfold supply candidatesOfType
  simp only [ABCInstance.candidates]
  trans ((Finset.univ.filter fun c : C =>
      candidateType inst c ∈
        (Finset.univ.filter fun R : Finset V => restrictVoterFinsetType A R = R')).card)
  · congr 1
    ext c
    simp [candidateType_restrictVoterFinsetInstance]
  · symm
    rw [Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset C))
      (t := (Finset.univ.filter fun R : Finset V => restrictVoterFinsetType A R = R'))
      (g := candidateType inst)]

lemma restrictVoterFinsetTypeFractional_le_supply
    (inst : ABCInstance V C k) (A : Finset V)
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (R' : Finset (Agenda V A)) :
    restrictVoterFinsetTypeFractional A x R' ≤
      (supply (restrictVoterFinsetInstance inst A) R' : ℝ) := by
  classical
  have hleft :
      restrictVoterFinsetTypeFractional A x R' =
        ∑ R ∈ (Finset.univ.filter fun R : Finset V => restrictVoterFinsetType A R = R'), x R := by
    unfold restrictVoterFinsetTypeFractional
    rw [Finset.sum_filter]
  have hsupply :
      (supply (restrictVoterFinsetInstance inst A) R' : ℝ) =
        ∑ R ∈ (Finset.univ.filter fun R : Finset V => restrictVoterFinsetType A R = R'),
          (supply inst R : ℝ) := by
    exact_mod_cast supply_restrictVoterFinsetInstance_eq_sum_filter inst A R'
  rw [hleft, hsupply]
  exact Finset.sum_le_sum fun R hR => (hxfeas.1 R).2

lemma restrictVoterFinsetTypeFractional_nonneg
    (inst : ABCInstance V C k) (A : Finset V)
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (R' : Finset (Agenda V A)) :
    0 ≤ restrictVoterFinsetTypeFractional A x R' := by
  classical
  unfold restrictVoterFinsetTypeFractional
  exact Finset.sum_nonneg fun R hR => by
    by_cases hproj : restrictVoterFinsetType A R = R'
    · simp [hproj, (hxfeas.1 R).1]
    · simp [hproj]

lemma restrictVoterFinsetTypeFractional_feasible
    (inst : ABCInstance V C k) (A : Finset V)
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x) :
    IsTypeFractionalFeasibleTotal
      (restrictVoterFinsetInstance inst A) (restrictVoterFinsetTypeFractional A x) := by
  constructor
  · intro R'
    exact ⟨restrictVoterFinsetTypeFractional_nonneg inst A x hxfeas R',
      restrictVoterFinsetTypeFractional_le_supply inst A x hxfeas R'⟩
  · rw [sum_restrictVoterFinsetTypeFractional]
    exact hxfeas.2

lemma typeFractionallyFeasible_restrictVoterFinsetInstance
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V) (A : Finset V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i) :
    TypeFractionallyFeasibleUtility (restrictVoterFinsetInstance inst A) (fun i => u i.1) := by
  refine ⟨restrictVoterFinsetTypeFractional A x,
    restrictVoterFinsetTypeFractional_feasible inst A x hxfeas, ?_⟩
  intro i
  rw [typeFractionalUtility_restrictVoterFinsetTypeFractional]
  exact hxu i.1

lemma mem_removeCandidateInstance_approves
    (inst : ABCInstance V C k) (hk : 2 ≤ k) (cstar : C)
    (i : V) (c : {c : C // c ≠ cstar}) :
    c ∈ (removeCandidateInstance inst hk cstar).approves i ↔ c.1 ∈ inst.approves i := by
  constructor
  · intro hc
    simp [removeCandidateInstance] at hc
    rcases hc with ⟨a, ha, hEq⟩
    have hval : a = c.1 := by exact congrArg Subtype.val hEq
    rw [← hval]
    exact ha.1
  · intro hc
    simp [removeCandidateInstance]
    refine ⟨c.1, ⟨hc, c.2⟩, ?_⟩
    ext
    rfl

lemma candidateType_removeCandidateInstance
    (inst : ABCInstance V C k) (hk : 2 ≤ k) (cstar : C)
    (c : {c : C // c ≠ cstar}) :
    candidateType (removeCandidateInstance inst hk cstar) c = candidateType inst c.1 := by
  unfold candidateType
  ext i
  simp [mem_removeCandidateInstance_approves]

lemma mem_deleteCandidateInstance_approves
    (inst : ABCInstance V C k) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1)
    (i : V) (c : {c : C // c ≠ cstar}) :
    c ∈ (deleteCandidateInstance inst cstar hkcard).approves i ↔ c.1 ∈ inst.approves i := by
  constructor
  · intro hc
    simp [deleteCandidateInstance] at hc
    rcases hc with ⟨a, ha, hEq⟩
    have hval : a = c.1 := by exact congrArg Subtype.val hEq
    rw [← hval]
    exact ha.1
  · intro hc
    simp [deleteCandidateInstance]
    refine ⟨c.1, ⟨hc, c.2⟩, ?_⟩
    ext
    rfl

lemma candidateType_deleteCandidateInstance
    (inst : ABCInstance V C k) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1)
    (c : {c : C // c ≠ cstar}) :
    candidateType (deleteCandidateInstance inst cstar hkcard) c = candidateType inst c.1 := by
  unfold candidateType
  ext i
  simp [mem_deleteCandidateInstance_approves]

lemma available_of_removeCandidateInstance_available
    (inst : ABCInstance V C k) (hk : 2 ≤ k) (cstar : C) (R : Finset V) :
    R ∈ availableTypes (removeCandidateInstance inst hk cstar) → R ∈ availableTypes inst := by
  intro hR
  have hpos : 0 < supply (removeCandidateInstance inst hk cstar) R := by
    simpa [availableTypes] using hR
  unfold supply candidatesOfType at hpos
  rcases Finset.card_pos.mp hpos with ⟨c, hc⟩
  have hctype : candidateType inst c.1 = R := by
    have hct := candidateType_removeCandidateInstance inst hk cstar c
    simpa [hct] using hc
  have hposOrig : 0 < supply inst R := by
    unfold supply candidatesOfType
    refine Finset.card_pos.mpr ⟨c.1, ?_⟩
    simp [hctype]
  simpa [availableTypes] using hposOrig

lemma exists_candidate_of_availableType
    (inst : ABCInstance V C k) {R : Finset V}
    (hR : R ∈ availableTypes inst) :
    ∃ c : C, candidateType inst c = R := by
  have hpos : 0 < supply inst R := by
    simpa [availableTypes] using hR
  unfold supply candidatesOfType at hpos
  rcases Finset.card_pos.mp hpos with ⟨c, hc⟩
  exact ⟨c, (Finset.mem_filter.mp hc).2⟩

lemma supply_removeCandidateInstance_eq_filter_ne
    (inst : ABCInstance V C k) (hk : 2 ≤ k) (cstar : C) (R : Finset V) :
    supply (removeCandidateInstance inst hk cstar) R =
      ((candidatesOfType inst R).filter fun c => c ≠ cstar).card := by
  simp only [supply, candidatesOfType, ABCInstance.candidates]
  let f : {c : C // c ≠ cstar} → C := fun c => c.1
  have hinj : Function.Injective f := by
    intro a b h
    exact Subtype.ext h
  have hcard := Finset.card_image_of_injective
    (s := (Finset.univ.filter fun c : {c : C // c ≠ cstar} =>
      candidateType (removeCandidateInstance inst hk cstar) c = R)) (f := f) hinj
  rw [← hcard]
  congr 1
  ext c
  simp [f, candidateType_removeCandidateInstance]

lemma supply_removeCandidateInstance_of_candidateType_eq
    (inst : ABCInstance V C k) (hk : 2 ≤ k) (cstar : C) (R : Finset V)
    (hctype : candidateType inst cstar = R) :
    supply (removeCandidateInstance inst hk cstar) R + 1 = supply inst R := by
  rw [supply_removeCandidateInstance_eq_filter_ne]
  simp only [supply, candidatesOfType, ABCInstance.candidates]
  have hmem : cstar ∈ Finset.univ.filter fun c : C => candidateType inst c = R := by
    simp [hctype]
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  have hsets :
      ({c ∈ (Finset.univ.filter fun c : C => candidateType inst c = R) | c ≠ cstar}) =
        (Finset.univ.filter fun c : C => candidateType inst c = R).erase cstar := by
    ext c
    by_cases hc : c = cstar
    · subst c
      simp [hctype]
    · simp [hc]
  exact congrArg Finset.card hsets

lemma supply_removeCandidateInstance_of_candidateType_ne
    (inst : ABCInstance V C k) (hk : 2 ≤ k) (cstar : C) (R : Finset V)
    (hctype : candidateType inst cstar ≠ R) :
    supply (removeCandidateInstance inst hk cstar) R = supply inst R := by
  rw [supply_removeCandidateInstance_eq_filter_ne]
  simp only [supply, candidatesOfType, ABCInstance.candidates]
  have hsets :
      ({c ∈ (Finset.univ.filter fun c : C => candidateType inst c = R) | c ≠ cstar}) =
        (Finset.univ.filter fun c : C => candidateType inst c = R) := by
    ext c
    by_cases hc : c = cstar
    · subst c
      simp [hctype]
    · simp [hc]
  exact congrArg Finset.card hsets

lemma supply_removeCandidateInstance_le
    (inst : ABCInstance V C k) (hk : 2 ≤ k) (cstar : C) (R : Finset V) :
    supply (removeCandidateInstance inst hk cstar) R ≤ supply inst R := by
  by_cases hctype : candidateType inst cstar = R
  · have h := supply_removeCandidateInstance_of_candidateType_eq inst hk cstar R hctype
    omega
  · rw [supply_removeCandidateInstance_of_candidateType_ne inst hk cstar R hctype]

lemma supply_deleteCandidateInstance_eq_filter_ne
    (inst : ABCInstance V C k) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1) (R : Finset V) :
    supply (deleteCandidateInstance inst cstar hkcard) R =
      ((candidatesOfType inst R).filter fun c => c ≠ cstar).card := by
  simp only [supply, candidatesOfType, ABCInstance.candidates]
  let f : {c : C // c ≠ cstar} → C := fun c => c.1
  have hinj : Function.Injective f := by
    intro a b h
    exact Subtype.ext h
  have hcard := Finset.card_image_of_injective
    (s := (Finset.univ.filter fun c : {c : C // c ≠ cstar} =>
      candidateType (deleteCandidateInstance inst cstar hkcard) c = R)) (f := f) hinj
  rw [← hcard]
  congr 1
  ext c
  simp [f, candidateType_deleteCandidateInstance]

lemma supply_deleteCandidateInstance_of_candidateType_eq
    (inst : ABCInstance V C k) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1) (R : Finset V)
    (hctype : candidateType inst cstar = R) :
    supply (deleteCandidateInstance inst cstar hkcard) R + 1 = supply inst R := by
  rw [supply_deleteCandidateInstance_eq_filter_ne]
  simp only [supply, candidatesOfType, ABCInstance.candidates]
  have hmem : cstar ∈ Finset.univ.filter fun c : C => candidateType inst c = R := by
    simp [hctype]
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  have hsets :
      ({c ∈ (Finset.univ.filter fun c : C => candidateType inst c = R) | c ≠ cstar}) =
        (Finset.univ.filter fun c : C => candidateType inst c = R).erase cstar := by
    ext c
    by_cases hc : c = cstar
    · subst c
      simp [hctype]
    · simp [hc]
  exact congrArg Finset.card hsets

lemma supply_deleteCandidateInstance_of_candidateType_ne
    (inst : ABCInstance V C k) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1) (R : Finset V)
    (hctype : candidateType inst cstar ≠ R) :
    supply (deleteCandidateInstance inst cstar hkcard) R = supply inst R := by
  rw [supply_deleteCandidateInstance_eq_filter_ne]
  simp only [supply, candidatesOfType, ABCInstance.candidates]
  have hsets :
      ({c ∈ (Finset.univ.filter fun c : C => candidateType inst c = R) | c ≠ cstar}) =
        (Finset.univ.filter fun c : C => candidateType inst c = R) := by
    ext c
    by_cases hc : c = cstar
    · subst c
      simp [hctype]
    · simp [hc]
  exact congrArg Finset.card hsets

lemma supply_deleteCandidateInstance_le
    (inst : ABCInstance V C k) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1) (R : Finset V) :
    supply (deleteCandidateInstance inst cstar hkcard) R ≤ supply inst R := by
  by_cases hctype : candidateType inst cstar = R
  · have h := supply_deleteCandidateInstance_of_candidateType_eq inst cstar hkcard R hctype
    omega
  · rw [supply_deleteCandidateInstance_of_candidateType_ne inst cstar hkcard R hctype]

lemma sum_supply_eq_card_candidates (inst : ABCInstance V C k) :
    (∑ R : Finset V, supply inst R) = Fintype.card C := by
  unfold supply candidatesOfType
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [ABCInstance.candidates]

lemma typeCommitteeWithinSupply_add_deleted_candidate_type
    (inst : ABCInstance V C k) (hk : 2 ≤ k) (cstar : C)
    (z : TypeCommittee V)
    (hz : typeCommitteeWithinSupply (removeCandidateInstance inst hk cstar) z) :
    z (candidateType inst cstar) + 1 ≤ supply inst (candidateType inst cstar) := by
  have hzR := hz (candidateType inst cstar)
  have hsupply :=
    supply_removeCandidateInstance_of_candidateType_eq inst hk cstar (candidateType inst cstar) rfl
  omega

@[simp] lemma supply_decrementCommitteeSizeInstance
    (inst : ABCInstance V C k) (hk : 2 ≤ k) (R : Finset V) :
    supply (decrementCommitteeSizeInstance inst hk) R = supply inst R := by
  simp [supply, candidatesOfType, candidateType, decrementCommitteeSizeInstance]

@[simp] lemma availableTypes_decrementCommitteeSizeInstance
    (inst : ABCInstance V C k) (hk : 2 ≤ k) :
    availableTypes (decrementCommitteeSizeInstance inst hk) = availableTypes inst := by
  ext R
  simp [availableTypes]

@[simp] lemma availableTypeCount_decrementCommitteeSizeInstance
    (inst : ABCInstance V C k) (hk : 2 ≤ k) :
    availableTypeCount (decrementCommitteeSizeInstance inst hk) = availableTypeCount inst := by
  simp [availableTypeCount]

@[simp] lemma voterTypeDegree_decrementCommitteeSizeInstance
    (inst : ABCInstance V C k) (hk : 2 ≤ k) (i : V) :
    voterTypeDegree (decrementCommitteeSizeInstance inst hk) i = voterTypeDegree inst i := by
  simp [voterTypeDegree]

lemma typeCommitteeSize_add_single
    (z : TypeCommittee V) (Rstar : Finset V) :
    typeCommitteeSize (fun R => z R + if R = Rstar then 1 else 0) =
      typeCommitteeSize z + 1 := by
  unfold typeCommitteeSize
  calc
    (∑ R : Finset V, (z R + if R = Rstar then 1 else 0)) =
        (∑ R : Finset V, z R) + ∑ R : Finset V, if R = Rstar then 1 else 0 := by
          rw [Finset.sum_add_distrib]
    _ = (∑ R : Finset V, z R) + 1 := by
          congr 1
          rw [Finset.sum_eq_single Rstar]
          · simp
          · intro R _hR hne
            simp [hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ Rstar))

lemma typeCommitteeWithinSupply_add_single
    (inst : ABCInstance V C k) (z : TypeCommittee V) (Rstar : Finset V)
    (hz : typeCommitteeWithinSupply inst z)
    (hcap : z Rstar + 1 ≤ supply inst Rstar) :
    typeCommitteeWithinSupply inst (fun R => z R + if R = Rstar then 1 else 0) := by
  intro R
  by_cases hR : R = Rstar
  · subst R
    simp [hcap]
  · simp [hR, hz R]

lemma typeCommitteeUtility_add_single_lower
    (z : TypeCommittee V) (Rstar : Finset V) (i : V) :
    typeCommitteeUtility z i + (if i ∈ Rstar then 1 else 0) ≤
      typeCommitteeUtility (fun R => z R + if R = Rstar then 1 else 0) i := by
  unfold typeCommitteeUtility
  by_cases hi : i ∈ Rstar
  · simp [hi]
    have hsingle :
        (1 : ℕ) ≤
          ∑ R : Finset V, if i ∈ R then (if R = Rstar then 1 else 0) else 0 := by
      rw [Finset.sum_eq_single Rstar]
      · simp [hi]
      · intro R _hR hne
        by_cases hiR : i ∈ R <;> simp [hiR, hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ Rstar))
    calc
      (∑ R : Finset V, if i ∈ R then z R else 0) + 1 ≤
          (∑ R : Finset V, if i ∈ R then z R else 0) +
            ∑ R : Finset V, if i ∈ R then (if R = Rstar then 1 else 0) else 0 := by
            exact Nat.add_le_add_left hsingle _
      _ = ∑ R : Finset V,
            ((if i ∈ R then z R else 0) +
              (if i ∈ R then (if R = Rstar then 1 else 0) else 0)) := by
            rw [Finset.sum_add_distrib]
      _ = ∑ R : Finset V, if i ∈ R then z R + if R = Rstar then 1 else 0 else 0 := by
            apply Finset.sum_congr rfl
            intro R _hR
            by_cases hiR : i ∈ R <;> simp [hiR]
  · simp [hi]
    apply Finset.sum_le_sum
    intro R _hR
    by_cases hiR : i ∈ R
    · simp [hiR]
    · simp [hiR]

lemma typeIntegrallyFeasible_add_single_of_sub_single
    (inst : ABCInstance V C k) (u : V → ℤ) (Rstar : Finset V)
    (hk : 2 ≤ k)
    (hsmall : TypeIntegrallyFeasibleUtility (decrementCommitteeSizeInstance inst hk)
      (fun i => u i - if i ∈ Rstar then 1 else 0))
    (hcap : ∀ z : TypeCommittee V,
      typeCommitteeWithinSupply (decrementCommitteeSizeInstance inst hk) z →
      z Rstar + 1 ≤ supply inst Rstar) :
    TypeIntegrallyFeasibleUtility inst u := by
  rcases hsmall with ⟨z, hzcap, hzsize, hzu⟩
  refine ⟨fun R => z R + if R = Rstar then 1 else 0, ?_, ?_, ?_⟩
  · apply typeCommitteeWithinSupply_add_single inst z Rstar
    · intro R
      rw [← supply_decrementCommitteeSizeInstance inst hk R]
      exact hzcap R
    · exact hcap z hzcap
  · rw [typeCommitteeSize_add_single]
    have hzsize' : typeCommitteeSize z ≤ k - 1 := hzsize
    omega
  · intro i
    have hutilLower := typeCommitteeUtility_add_single_lower z Rstar i
    by_cases hi : i ∈ Rstar
    · have hzu_i : u i - 1 ≤ (typeCommitteeUtility z i : ℤ) := by
        simpa [hi] using hzu i
      have htarget : u i ≤ (typeCommitteeUtility z i : ℤ) + 1 := by
        omega
      have hnat :
          typeCommitteeUtility z i + 1 ≤
            typeCommitteeUtility (fun R => z R + if R = Rstar then 1 else 0) i := by
        simpa [hi] using hutilLower
      exact le_trans htarget (by exact_mod_cast hnat)
    · have hzu_i : u i ≤ (typeCommitteeUtility z i : ℤ) := by
        simpa [hi] using hzu i
      have hnat :
          typeCommitteeUtility z i ≤
            typeCommitteeUtility (fun R => z R + if R = Rstar then 1 else 0) i := by
        simpa [hi] using hutilLower
      have hnatInt :
          (typeCommitteeUtility z i : ℤ) ≤
            (typeCommitteeUtility (fun R => z R + if R = Rstar then 1 else 0) i : ℤ) := by
        exact_mod_cast hnat
      exact le_trans hzu_i hnatInt

lemma typeIntegrallyFeasible_add_deleted_candidate_of_sub_single
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C) (hk : 2 ≤ k)
    (hsmall : TypeIntegrallyFeasibleUtility (removeCandidateInstance inst hk cstar)
      (fun i => u i - if i ∈ candidateType inst cstar then 1 else 0)) :
    TypeIntegrallyFeasibleUtility inst u := by
  rcases hsmall with ⟨z, hzcap, hzsize, hzu⟩
  refine ⟨fun R => z R + if R = candidateType inst cstar then 1 else 0, ?_, ?_, ?_⟩
  · intro R
    by_cases hR : R = candidateType inst cstar
    · subst R
      simpa using typeCommitteeWithinSupply_add_deleted_candidate_type inst hk cstar z hzcap
    · simp [hR]
      exact le_trans (hzcap R) (supply_removeCandidateInstance_le inst hk cstar R)
  · rw [typeCommitteeSize_add_single]
    have hzsize' : typeCommitteeSize z ≤ k - 1 := hzsize
    omega
  · intro i
    have hutilLower := typeCommitteeUtility_add_single_lower z (candidateType inst cstar) i
    by_cases hi : i ∈ candidateType inst cstar
    · have hzu_i : u i - 1 ≤ (typeCommitteeUtility z i : ℤ) := by
        simpa [hi] using hzu i
      have htarget : u i ≤ (typeCommitteeUtility z i : ℤ) + 1 := by
        omega
      have hnat :
          typeCommitteeUtility z i + 1 ≤
            typeCommitteeUtility
              (fun R => z R + if R = candidateType inst cstar then 1 else 0) i := by
        simpa [hi] using hutilLower
      have hnatInt :
          (typeCommitteeUtility z i : ℤ) + 1 ≤
            (typeCommitteeUtility
              (fun R => z R + if R = candidateType inst cstar then 1 else 0) i : ℤ) := by
        exact_mod_cast hnat
      exact le_trans htarget hnatInt
    · have hzu_i : u i ≤ (typeCommitteeUtility z i : ℤ) := by
        simpa [hi] using hzu i
      have hnat :
          typeCommitteeUtility z i ≤
            typeCommitteeUtility
              (fun R => z R + if R = candidateType inst cstar then 1 else 0) i := by
        simpa [hi] using hutilLower
      have hnatInt :
          (typeCommitteeUtility z i : ℤ) ≤
            (typeCommitteeUtility
              (fun R => z R + if R = candidateType inst cstar then 1 else 0) i : ℤ) := by
        exact_mod_cast hnat
      exact le_trans hzu_i hnatInt

omit [Fintype V] in
def deleteTypeUtility (u : V → ℤ) (Rstar : Finset V) : V → ℤ :=
  fun i => if i ∈ Rstar then if 1 ≤ u i then u i - 1 else 0 else u i

lemma deleteTypeUtility_nonneg
    (u : V → ℤ) (Rstar : Finset V)
    (hu_nonneg : ∀ i : V, 0 ≤ u i) :
    ∀ i : V, 0 ≤ deleteTypeUtility u Rstar i := by
  intro i
  unfold deleteTypeUtility
  by_cases hi : i ∈ Rstar
  · simp [hi]
    by_cases hui : 1 ≤ u i
    · simp [hui]
    · simp [hui]
  · simp [hi, hu_nonneg i]

lemma typeCommitteeUtility_nonneg (z : TypeCommittee V) (i : V) :
    0 ≤ (typeCommitteeUtility z i : ℤ) := by
  exact Int.natCast_nonneg _

lemma typeFractionalUtility_nonneg
    (x : TypeFractionalCommittee V)
    (hxnonneg : ∀ R : Finset V, 0 ≤ x R) (i : V) :
    0 ≤ typeFractionalUtility x i := by
  unfold typeFractionalUtility
  apply Finset.sum_nonneg
  intro R _hR
  by_cases hi : i ∈ R
  · simp [hi, hxnonneg R]
  · simp [hi]

lemma typeIntegrallyFeasible_add_deleted_candidate_of_deleteTypeUtility
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C) (hk : 2 ≤ k)
    (hsmall : TypeIntegrallyFeasibleUtility (removeCandidateInstance inst hk cstar)
      (deleteTypeUtility u (candidateType inst cstar))) :
    TypeIntegrallyFeasibleUtility inst u := by
  rcases hsmall with ⟨z, hzcap, hzsize, hzu⟩
  refine ⟨fun R => z R + if R = candidateType inst cstar then 1 else 0, ?_, ?_, ?_⟩
  · intro R
    by_cases hR : R = candidateType inst cstar
    · subst R
      simpa using typeCommitteeWithinSupply_add_deleted_candidate_type inst hk cstar z hzcap
    · simp [hR]
      exact le_trans (hzcap R) (supply_removeCandidateInstance_le inst hk cstar R)
  · rw [typeCommitteeSize_add_single]
    have hzsize' : typeCommitteeSize z ≤ k - 1 := hzsize
    omega
  · intro i
    have hutilLower := typeCommitteeUtility_add_single_lower z (candidateType inst cstar) i
    by_cases hi : i ∈ candidateType inst cstar
    · unfold deleteTypeUtility at hzu
      have hzu_i : (if 1 ≤ u i then u i - 1 else 0) ≤ (typeCommitteeUtility z i : ℤ) := by
        simpa [hi] using hzu i
      have htarget : u i ≤ (typeCommitteeUtility z i : ℤ) + 1 := by
        by_cases hui : 1 ≤ u i
        · have : u i - 1 ≤ (typeCommitteeUtility z i : ℤ) := by
            simpa [hui] using hzu_i
          omega
        · have hznonneg : 0 ≤ (typeCommitteeUtility z i : ℤ) :=
            typeCommitteeUtility_nonneg z i
          omega
      have hnat :
          typeCommitteeUtility z i + 1 ≤
            typeCommitteeUtility
              (fun R => z R + if R = candidateType inst cstar then 1 else 0) i := by
        simpa [hi] using hutilLower
      have hnatInt :
          (typeCommitteeUtility z i : ℤ) + 1 ≤
            (typeCommitteeUtility
              (fun R => z R + if R = candidateType inst cstar then 1 else 0) i : ℤ) := by
        exact_mod_cast hnat
      exact le_trans htarget hnatInt
    · unfold deleteTypeUtility at hzu
      have hzu_i : u i ≤ (typeCommitteeUtility z i : ℤ) := by
        simpa [hi] using hzu i
      have hnat :
          typeCommitteeUtility z i ≤
            typeCommitteeUtility
              (fun R => z R + if R = candidateType inst cstar then 1 else 0) i := by
        simpa [hi] using hutilLower
      have hnatInt :
          (typeCommitteeUtility z i : ℤ) ≤
            (typeCommitteeUtility
              (fun R => z R + if R = candidateType inst cstar then 1 else 0) i : ℤ) := by
        exact_mod_cast hnat
      exact le_trans hzu_i hnatInt

lemma typeIntegrallyFeasible_of_deleteCandidate
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1)
    (hsmall : TypeIntegrallyFeasibleUtility (deleteCandidateInstance inst cstar hkcard) u) :
    TypeIntegrallyFeasibleUtility inst u := by
  rcases hsmall with ⟨z, hzcap, hzsize, hzu⟩
  refine ⟨z, ?_, hzsize, hzu⟩
  intro R
  exact le_trans (hzcap R) (supply_deleteCandidateInstance_le inst cstar hkcard R)

lemma sum_sub_single_indicator
    (x : TypeFractionalCommittee V) (Rstar : Finset V) :
    (∑ R : Finset V, (x R - if R = Rstar then (1 : ℝ) else 0)) =
      (∑ R : Finset V, x R) - 1 := by
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single Rstar]
  · simp
  · intro R _hR hne
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ Rstar))

lemma typeFractionalUtility_sub_single_indicator
    (x : TypeFractionalCommittee V) (Rstar : Finset V) (i : V) :
    typeFractionalUtility (fun R => x R - if R = Rstar then (1 : ℝ) else 0) i =
      typeFractionalUtility x i - (if i ∈ Rstar then (1 : ℝ) else 0) := by
  by_cases hi : i ∈ Rstar
  · simp [hi]
    unfold typeFractionalUtility
    calc
      (∑ R : Finset V, if i ∈ R then x R - if R = Rstar then 1 else 0 else 0)
          = ∑ R : Finset V,
              ((if i ∈ R then x R else 0) - (if R = Rstar then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro R _hR
            by_cases hR : R = Rstar
            · subst R
              simp [hi]
            · by_cases hiR : i ∈ R <;> simp [hiR, hR]
      _ = (∑ R : Finset V, if i ∈ R then x R else 0) - 1 := by
            rw [Finset.sum_sub_distrib]
            congr 1
            rw [Finset.sum_eq_single Rstar]
            · simp
            · intro R _hR hne
              simp [hne]
            · intro hnot
              exact False.elim (hnot (Finset.mem_univ Rstar))
  · simp [hi]
    unfold typeFractionalUtility
    apply Finset.sum_congr rfl
    intro R _hR
    by_cases hR : R = Rstar
    · subst R
      simp [hi]
    · by_cases hiR : i ∈ R <;> simp [hiR, hR]

lemma typeFractionallyFeasible_sub_single_of_weight_ge_one
    (inst : ABCInstance V C k) (u : V → ℤ) (Rstar : Finset V)
    (hk : 2 ≤ k) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxR : 1 ≤ x Rstar) :
    TypeFractionallyFeasibleUtility (decrementCommitteeSizeInstance inst hk)
      (fun i => u i - if i ∈ Rstar then 1 else 0) := by
  let y : TypeFractionalCommittee V := fun R => x R - if R = Rstar then (1 : ℝ) else 0
  refine ⟨y, ?_, ?_⟩
  · constructor
    · intro R
      by_cases hR : R = Rstar
      · subst R
        constructor
        · simpa [y] using hxR
        · have hxupper := (hxfeas.1 Rstar).2
          simp [y]
          linarith
      · constructor
        · simp [y, hR, (hxfeas.1 R).1]
        · simp [y, hR]
          simpa using (hxfeas.1 R).2
    · have hsum_y : (∑ R : Finset V, y R) = (∑ R : Finset V, x R) - 1 := by
        simpa [y] using sum_sub_single_indicator x Rstar
      rw [hsum_y]
      have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub]
        · norm_num
        · omega
      rw [hkcast]
      linarith [hxfeas.2]
  · intro i
    have hutil_y :
        typeFractionalUtility y i =
          typeFractionalUtility x i - (if i ∈ Rstar then (1 : ℝ) else 0) := by
      simpa [y] using typeFractionalUtility_sub_single_indicator x Rstar i
    rw [hutil_y]
    by_cases hi : i ∈ Rstar
    · simp [hi]
      exact hxu i
    · simp [hi]
      exact hxu i

lemma typeFractionallyFeasible_removeCandidate_of_weight_ge_one
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C)
    (hk : 2 ≤ k) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxR : 1 ≤ x (candidateType inst cstar)) :
    TypeFractionallyFeasibleUtility (removeCandidateInstance inst hk cstar)
      (fun i => u i - if i ∈ candidateType inst cstar then 1 else 0) := by
  let Rstar := candidateType inst cstar
  let y : TypeFractionalCommittee V := fun R => x R - if R = Rstar then (1 : ℝ) else 0
  refine ⟨y, ?_, ?_⟩
  · constructor
    · intro R
      by_cases hR : R = Rstar
      · subst R
        constructor
        · simpa [y, Rstar] using hxR
        · have hxupper := (hxfeas.1 (candidateType inst cstar)).2
          have hsupply :=
            supply_removeCandidateInstance_of_candidateType_eq inst hk cstar
              (candidateType inst cstar) rfl
          have hsupplyReal :
              ((supply inst (candidateType inst cstar) : ℕ) : ℝ) =
                (supply (removeCandidateInstance inst hk cstar)
                  (candidateType inst cstar) : ℝ) + 1 := by
            exact_mod_cast hsupply.symm
          simp [y, Rstar]
          linarith
      · constructor
        · simp [y, hR, (hxfeas.1 R).1]
        · simp [y, hR]
          have hsupply :=
            supply_removeCandidateInstance_of_candidateType_ne inst hk cstar R
              (by simpa [Rstar] using (Ne.symm hR))
          rw [hsupply]
          exact (hxfeas.1 R).2
    · have hsum_y : (∑ R : Finset V, y R) = (∑ R : Finset V, x R) - 1 := by
        simpa [y, Rstar] using sum_sub_single_indicator x Rstar
      rw [hsum_y]
      have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub]
        · norm_num
        · omega
      rw [hkcast]
      linarith [hxfeas.2]
  · intro i
    have hutil_y :
        typeFractionalUtility y i =
          typeFractionalUtility x i - (if i ∈ Rstar then (1 : ℝ) else 0) := by
      simpa [y] using typeFractionalUtility_sub_single_indicator x Rstar i
    rw [hutil_y]
    by_cases hi : i ∈ Rstar
    · simp [Rstar, hi]
      exact hxu i
    · simp [Rstar, hi]
      exact hxu i

lemma typeFractionallyFeasible_deleteCandidate_of_zero_weight
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hzero : x (candidateType inst cstar) = 0) :
    TypeFractionallyFeasibleUtility (deleteCandidateInstance inst cstar hkcard) u := by
  refine ⟨x, ?_, hxu⟩
  constructor
  · intro R
    constructor
    · exact (hxfeas.1 R).1
    · by_cases hR : R = candidateType inst cstar
      · subst R
        simp [hzero]
      · have hsupply :=
          supply_deleteCandidateInstance_of_candidateType_ne inst cstar hkcard R
            (by simpa using Ne.symm hR)
        rw [hsupply]
        exact (hxfeas.1 R).2
  · exact hxfeas.2

lemma typeFractionallyFeasible_deleteCandidate_of_weight_lt_one
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxlt : x (candidateType inst cstar) < 1)
    (hsupply : 2 ≤ supply inst (candidateType inst cstar)) :
    TypeFractionallyFeasibleUtility (deleteCandidateInstance inst cstar hkcard) u := by
  refine ⟨x, ?_, hxu⟩
  constructor
  · intro R
    constructor
    · exact (hxfeas.1 R).1
    · by_cases hR : R = candidateType inst cstar
      · subst R
        have hsdel :=
          supply_deleteCandidateInstance_of_candidateType_eq inst cstar hkcard
            (candidateType inst cstar) rfl
        have hsdel_ge_one :
            (1 : ℝ) ≤
              (supply (deleteCandidateInstance inst cstar hkcard)
                (candidateType inst cstar) : ℝ) := by
          exact_mod_cast
            (by
              have : supply (deleteCandidateInstance inst cstar hkcard)
                    (candidateType inst cstar) + 1 =
                  supply inst (candidateType inst cstar) := hsdel
              omega : 1 ≤ supply (deleteCandidateInstance inst cstar hkcard)
                (candidateType inst cstar))
        exact le_trans (le_of_lt hxlt) hsdel_ge_one
      · have hsupply_eq :=
          supply_deleteCandidateInstance_of_candidateType_ne inst cstar hkcard R
            (by simpa using Ne.symm hR)
        rw [hsupply_eq]
        exact (hxfeas.1 R).2
  · exact hxfeas.2

lemma typeIntegrallyFeasible_of_deleteCandidate_integralizable_zero_weight
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hzero : x (candidateType inst cstar) = 0)
    (hu_nonneg : ∀ i : V, 0 ≤ u i)
    (hint : TypeIntegralizable (deleteCandidateInstance inst cstar hkcard)) :
    TypeIntegrallyFeasibleUtility inst u := by
  have hfracDel :=
    typeFractionallyFeasible_deleteCandidate_of_zero_weight
      inst u cstar hkcard x hxfeas hxu hzero
  have hsmall := hint u hu_nonneg hfracDel
  exact typeIntegrallyFeasible_of_deleteCandidate inst u cstar hkcard hsmall

lemma typeIntegrallyFeasible_of_deleteCandidate_integralizable_weight_lt_one
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C)
    (hkcard : k ≤ Fintype.card C - 1) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxlt : x (candidateType inst cstar) < 1)
    (hsupply : 2 ≤ supply inst (candidateType inst cstar))
    (hu_nonneg : ∀ i : V, 0 ≤ u i)
    (hint : TypeIntegralizable (deleteCandidateInstance inst cstar hkcard)) :
    TypeIntegrallyFeasibleUtility inst u := by
  have hfracDel :=
    typeFractionallyFeasible_deleteCandidate_of_weight_lt_one
      inst u cstar hkcard x hxfeas hxu hxlt hsupply
  have hsmall := hint u hu_nonneg hfracDel
  exact typeIntegrallyFeasible_of_deleteCandidate inst u cstar hkcard hsmall

lemma typeIntegrallyFeasible_of_sub_single_integralizable
    (inst : ABCInstance V C k) (u : V → ℤ) (Rstar : Finset V)
    (hk : 2 ≤ k)
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxR : 1 ≤ x Rstar)
    (hsub_nonneg : ∀ i : V, 0 ≤ u i - if i ∈ Rstar then 1 else 0)
    (hint : TypeIntegralizable (decrementCommitteeSizeInstance inst hk))
    (hcap : ∀ z : TypeCommittee V,
      typeCommitteeWithinSupply (decrementCommitteeSizeInstance inst hk) z →
      z Rstar + 1 ≤ supply inst Rstar) :
    TypeIntegrallyFeasibleUtility inst u := by
  have hfracSub :=
    typeFractionallyFeasible_sub_single_of_weight_ge_one inst u Rstar hk x hxfeas hxu hxR
  have hsmall := hint (fun i => u i - if i ∈ Rstar then 1 else 0) hsub_nonneg hfracSub
  exact typeIntegrallyFeasible_add_single_of_sub_single inst u Rstar hk hsmall hcap

lemma typeIntegrallyFeasible_of_removeCandidate_integralizable
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C) (hk : 2 ≤ k)
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxR : 1 ≤ x (candidateType inst cstar))
    (hsub_nonneg : ∀ i : V, 0 ≤ u i - if i ∈ candidateType inst cstar then 1 else 0)
    (hint : TypeIntegralizable (removeCandidateInstance inst hk cstar)) :
    TypeIntegrallyFeasibleUtility inst u := by
  have hfracSub :=
    typeFractionallyFeasible_removeCandidate_of_weight_ge_one inst u cstar hk x hxfeas hxu hxR
  have hsmall :=
    hint (fun i => u i - if i ∈ candidateType inst cstar then 1 else 0) hsub_nonneg hfracSub
  exact typeIntegrallyFeasible_add_deleted_candidate_of_sub_single inst u cstar hk hsmall

omit [Fintype V] in
lemma sub_single_nonneg_of_one_le_on_type
    (u : V → ℤ) (Rstar : Finset V)
    (hu_nonneg : ∀ i : V, 0 ≤ u i)
    (hu_one : ∀ i : V, i ∈ Rstar → 1 ≤ u i) :
    ∀ i : V, 0 ≤ u i - if i ∈ Rstar then 1 else 0 := by
  intro i
  by_cases hi : i ∈ Rstar
  · simp [hi]
    exact hu_one i hi
  · simp [hi]
    exact hu_nonneg i

lemma typeIntegrallyFeasible_of_removeCandidate_integralizable_of_one_le_on_type
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C) (hk : 2 ≤ k)
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxR : 1 ≤ x (candidateType inst cstar))
    (hu_nonneg : ∀ i : V, 0 ≤ u i)
    (hu_one : ∀ i : V, i ∈ candidateType inst cstar → 1 ≤ u i)
    (hint : TypeIntegralizable (removeCandidateInstance inst hk cstar)) :
    TypeIntegrallyFeasibleUtility inst u := by
  exact typeIntegrallyFeasible_of_removeCandidate_integralizable inst u cstar hk x hxfeas hxu hxR
    (sub_single_nonneg_of_one_le_on_type u (candidateType inst cstar) hu_nonneg hu_one) hint

lemma typeFractionallyFeasible_removeCandidate_of_weight_ge_one_deleteTypeUtility
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C)
    (hk : 2 ≤ k) (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxR : 1 ≤ x (candidateType inst cstar)) :
    TypeFractionallyFeasibleUtility (removeCandidateInstance inst hk cstar)
      (deleteTypeUtility u (candidateType inst cstar)) := by
  rcases typeFractionallyFeasible_removeCandidate_of_weight_ge_one
      inst u cstar hk x hxfeas hxu hxR with
    ⟨y, hyfeas, hyu⟩
  refine ⟨y, hyfeas, ?_⟩
  intro i
  unfold deleteTypeUtility
  by_cases hi : i ∈ candidateType inst cstar
  · simp [hi]
    by_cases hui : 1 ≤ u i
    · simp [hui]
      simpa [hi] using hyu i
    · simp [hui]
      exact typeFractionalUtility_nonneg y (fun R => (hyfeas.1 R).1) i
  · simpa [hi] using hyu i

lemma typeIntegrallyFeasible_of_removeCandidate_integralizable_deleteTypeUtility
    (inst : ABCInstance V C k) (u : V → ℤ) (cstar : C) (hk : 2 ≤ k)
    (x : TypeFractionalCommittee V)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hxR : 1 ≤ x (candidateType inst cstar))
    (hu_nonneg : ∀ i : V, 0 ≤ u i)
    (hint : TypeIntegralizable (removeCandidateInstance inst hk cstar)) :
    TypeIntegrallyFeasibleUtility inst u := by
  have hfracSub :=
    typeFractionallyFeasible_removeCandidate_of_weight_ge_one_deleteTypeUtility
      inst u cstar hk x hxfeas hxu hxR
  have hsmall :=
    hint (deleteTypeUtility u (candidateType inst cstar))
      (deleteTypeUtility_nonneg u (candidateType inst cstar) hu_nonneg) hfracSub
  exact typeIntegrallyFeasible_add_deleted_candidate_of_deleteTypeUtility
    inst u cstar hk hsmall

/-- Every approval-pattern type has at most one candidate available. -/
def IsZeroOneSupply (inst : ABCInstance V C k) : Prop :=
  ∀ R : Finset V, supply inst R ≤ 1

/-- Available approval-pattern types form an antichain under inclusion. -/
def AvailableTypesAntichain (inst : ABCInstance V C k) : Prop :=
  ∀ ⦃R S : Finset V⦄, R ∈ availableTypes inst → S ∈ availableTypes inst →
    R ⊆ S → R = S

@[simp] lemma mem_availableTypes_iff (inst : ABCInstance V C k) (R : Finset V) :
    R ∈ availableTypes inst ↔ 0 < supply inst R := by
  simp [availableTypes]

lemma candidateType_injective_of_zeroOneSupply
    (inst : ABCInstance V C k)
    (hone : IsZeroOneSupply inst) :
    Function.Injective (candidateType inst) := by
  intro c d htype
  by_contra hne
  let R := candidateType inst c
  have hmemc : c ∈ candidatesOfType inst R := by
    simp [R, candidatesOfType]
  have hmemd : d ∈ candidatesOfType inst R := by
    simp [R, candidatesOfType, ← htype]
  have hcard_gt : 1 < (candidatesOfType inst R).card := by
    rw [Finset.one_lt_card]
    exact ⟨c, hmemc, d, hmemd, hne⟩
  have hsupply_gt : 1 < supply inst R := by
    simpa [supply] using hcard_gt
  have havail : R ∈ availableTypes inst :=
    (mem_availableTypes_iff inst R).mpr (by omega)
  have hle := hone R
  omega

lemma exists_selected_certificate_of_candidate_committee_zeroOne
    (inst : ABCInstance V C k) (u : V → ℤ)
    (hone : IsZeroOneSupply inst)
    (W : Finset C)
    (hWsize : W.card ≤ k)
    (hWu : ∀ i : V,
      u i ≤ (((W.filter fun c => i ∈ candidateType inst c).card : ℕ) : ℤ)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  classical
  let S : Finset (Finset V) := W.image (candidateType inst)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro R hR
    rcases Finset.mem_image.mp hR with ⟨c, hcW, rfl⟩
    rw [mem_availableTypes_iff]
    unfold supply candidatesOfType
    have hmem : c ∈ (Finset.univ.filter fun d : C => candidateType inst d = candidateType inst c) := by
      simp
    exact Finset.card_pos.mpr ⟨c, hmem⟩
  · exact le_trans (Finset.card_image_le) hWsize
  · intro i
    have hfilter :
        S.filter (fun R => i ∈ R) =
          (W.filter fun c => i ∈ candidateType inst c).image (candidateType inst) := by
      ext R
      constructor
      · intro hR
        rcases Finset.mem_filter.mp hR with ⟨hRS, hiR⟩
        rcases Finset.mem_image.mp hRS with ⟨c, hcW, hcR⟩
        apply Finset.mem_image.mpr
        refine ⟨c, ?_, hcR⟩
        exact Finset.mem_filter.mpr ⟨hcW, by simpa [hcR] using hiR⟩
      · intro hR
        rcases Finset.mem_image.mp hR with ⟨c, hcW, hcR⟩
        rcases Finset.mem_filter.mp hcW with ⟨hcWmem, hic⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c, hcWmem, hcR⟩,
          by simpa [← hcR] using hic⟩
    rw [hfilter]
    have hinj : Set.InjOn (candidateType inst)
        ↑(W.filter fun c => i ∈ candidateType inst c) := by
      intro c hc d hd hcd
      exact candidateType_injective_of_zeroOneSupply inst hone hcd
    rw [Finset.card_image_of_injOn hinj]
    exact hWu i

lemma exists_selected_certificate_on_voters_of_candidate_committee_zeroOne
    (inst : ABCInstance V C k) (u : V → ℤ)
    (P : V → Prop)
    (hone : IsZeroOneSupply inst)
    (W : Finset C)
    (hWsize : W.card ≤ k)
    (hWu : ∀ i : V, P i →
      u i ≤ (((W.filter fun c => i ∈ candidateType inst c).card : ℕ) : ℤ)) :
    ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V, P i →
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ) := by
  classical
  let S : Finset (Finset V) := W.image (candidateType inst)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro R hR
    rcases Finset.mem_image.mp hR with ⟨c, hcW, rfl⟩
    rw [mem_availableTypes_iff]
    unfold supply candidatesOfType
    have hmem : c ∈ (Finset.univ.filter fun d : C => candidateType inst d = candidateType inst c) := by
      simp
    exact Finset.card_pos.mpr ⟨c, hmem⟩
  · exact le_trans (Finset.card_image_le) hWsize
  · intro i hiP
    have hfilter :
        S.filter (fun R => i ∈ R) =
          (W.filter fun c => i ∈ candidateType inst c).image (candidateType inst) := by
      ext R
      constructor
      · intro hR
        rcases Finset.mem_filter.mp hR with ⟨hRS, hiR⟩
        rcases Finset.mem_image.mp hRS with ⟨c, hcW, hcR⟩
        apply Finset.mem_image.mpr
        refine ⟨c, ?_, hcR⟩
        exact Finset.mem_filter.mpr ⟨hcW, by simpa [hcR] using hiR⟩
      · intro hR
        rcases Finset.mem_image.mp hR with ⟨c, hcW, hcR⟩
        rcases Finset.mem_filter.mp hcW with ⟨hcWmem, hic⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c, hcWmem, hcR⟩,
          by simpa [← hcR] using hic⟩
    rw [hfilter]
    have hinj : Set.InjOn (candidateType inst)
        ↑(W.filter fun c => i ∈ candidateType inst c) := by
      intro c hc d hd hcd
      exact candidateType_injective_of_zeroOneSupply inst hone hcd
    rw [Finset.card_image_of_injOn hinj]
    exact hWu i hiP

lemma card_filter_candidateType_mem_eq_typeCommitteeUtility
    (inst : ABCInstance V C k) (z : TypeCommittee V) (W : Finset C)
    (hW_counts : ∀ R : Finset V,
      (W.filter fun c => candidateType inst c = R).card = z R)
    (i : V) :
    (W.filter fun c => i ∈ candidateType inst c).card =
      typeCommitteeUtility z i := by
  classical
  unfold typeCommitteeUtility
  simp_rw [← hW_counts]
  rw [← Finset.sum_filter]
  rw [Finset.sum_card_fiberwise_eq_card_filter
    (s := W)
    (t := (Finset.univ.filter fun R : Finset V => i ∈ R))
    (g := candidateType inst)]
  simp

lemma card_eq_typeCommitteeSize_of_type_counts
    (inst : ABCInstance V C k) (z : TypeCommittee V) (W : Finset C)
    (hW_counts : ∀ R : Finset V,
      (W.filter fun c => candidateType inst c = R).card = z R) :
    W.card = typeCommitteeSize z := by
  classical
  unfold typeCommitteeSize
  simp_rw [← hW_counts]
  rw [Finset.sum_card_fiberwise_eq_card_filter
    (s := W)
    (t := (Finset.univ : Finset (Finset V)))
    (g := candidateType inst)]
  simp

lemma card_filter_projected_candidateType_mem_eq_typeCommitteeUtility
    (inst : ABCInstance V C k) (A : Finset V)
    (z : TypeCommittee (Agenda V A)) (W : Finset C)
    (hW_counts : ∀ R : Finset (Agenda V A),
      (W.filter fun c => restrictVoterFinsetType A (candidateType inst c) = R).card = z R)
    (i : Agenda V A) :
    (W.filter fun c => i.1 ∈ candidateType inst c).card =
      typeCommitteeUtility z i := by
  classical
  unfold typeCommitteeUtility
  simp_rw [← hW_counts]
  rw [← Finset.sum_filter]
  rw [Finset.sum_card_fiberwise_eq_card_filter
    (s := W)
    (t := (Finset.univ.filter fun R : Finset (Agenda V A) => i ∈ R))
    (g := fun c => restrictVoterFinsetType A (candidateType inst c))]
  simp

lemma card_eq_typeCommitteeSize_of_projected_type_counts
    (inst : ABCInstance V C k) (A : Finset V)
    (z : TypeCommittee (Agenda V A)) (W : Finset C)
    (hW_counts : ∀ R : Finset (Agenda V A),
      (W.filter fun c => restrictVoterFinsetType A (candidateType inst c) = R).card = z R) :
    W.card = typeCommitteeSize z := by
  classical
  unfold typeCommitteeSize
  simp_rw [← hW_counts]
  rw [Finset.sum_card_fiberwise_eq_card_filter
    (s := W)
    (t := (Finset.univ : Finset (Finset (Agenda V A))))
    (g := fun c => restrictVoterFinsetType A (candidateType inst c))]
  simp

theorem exists_candidate_committee_with_projected_type_counts
    (inst : ABCInstance V C k) (A : Finset V)
    (z : TypeCommittee (Agenda V A))
    (hzcap : typeCommitteeWithinSupply (restrictVoterFinsetInstance inst A) z) :
    ∃ W : Finset C,
      W.card = typeCommitteeSize z ∧
      ∀ R : Finset (Agenda V A),
        (W.filter fun c => restrictVoterFinsetType A (candidateType inst c) = R).card = z R := by
  classical
  let f : C → Finset (Agenda V A) := fun c =>
    restrictVoterFinsetType A (candidateType inst c)
  have hsupply : ∀ R : Finset (Agenda V A),
      supply (restrictVoterFinsetInstance inst A) R =
        (Finset.univ.filter fun c : C => f c = R).card := by
    intro R
    unfold supply candidatesOfType f
    congr 1
    ext c
    simp [candidateType_restrictVoterFinsetInstance]
  have hchoose : ∀ R : Finset (Agenda V A),
      ∃ T : Finset C,
        T ⊆ (Finset.univ.filter fun c : C => f c = R) ∧ T.card = z R := by
    intro R
    apply Finset.exists_subset_card_eq
    rw [← hsupply R]
    exact hzcap R
  let T : Finset (Agenda V A) → Finset C := fun R => Classical.choose (hchoose R)
  have hTsub : ∀ R : Finset (Agenda V A),
      T R ⊆ (Finset.univ.filter fun c : C => f c = R) := by
    intro R
    exact (Classical.choose_spec (hchoose R)).1
  have hTcard : ∀ R : Finset (Agenda V A), (T R).card = z R := by
    intro R
    exact (Classical.choose_spec (hchoose R)).2
  let W : Finset C := (Finset.univ : Finset (Finset (Agenda V A))).biUnion T
  have hcounts : ∀ R : Finset (Agenda V A),
      (W.filter fun c => f c = R).card = z R := by
    intro R
    have hfilter_eq : W.filter (fun c => f c = R) = T R := by
      ext c
      constructor
      · intro hc
        rcases Finset.mem_filter.mp hc with ⟨hcW, hfc⟩
        rcases Finset.mem_biUnion.mp hcW with ⟨R', _hR', hcT⟩
        have hfc' : f c = R' := by
          exact (Finset.mem_filter.mp (hTsub R' hcT)).2
        have hRR' : R' = R := hfc'.symm.trans hfc
        simpa [hRR'] using hcT
      · intro hcT
        exact Finset.mem_filter.mpr ⟨
          Finset.mem_biUnion.mpr ⟨R, by simp, hcT⟩,
          (Finset.mem_filter.mp (hTsub R hcT)).2⟩
    rw [hfilter_eq]
    exact hTcard R
  refine ⟨W, ?_, ?_⟩
  · exact card_eq_typeCommitteeSize_of_projected_type_counts inst A z W hcounts
  · intro R
    exact hcounts R


end ABCVoting.Existence.CoreFewVoters
