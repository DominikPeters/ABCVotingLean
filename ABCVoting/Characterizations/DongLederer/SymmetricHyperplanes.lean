import ABCVoting.Characterizations.DongLederer.HyperplaneSeparation

namespace DongLederer

open scoped BigOperators

variable {C : Type*} [DecidableEq C]

/-
TODO: hyperplanes lemma (symmetrized separating functionals).

Sketch (paper Lemma `hyperplanes`):
- Start from a choice of separating functionals `u W1 W2` from `jointHyperplane`.
- Use `jointEasySymmetry` to transport separation under candidate permutations.
- Average over stabilizers to obtain symmetric `hat u` with
  `hat u W1 W2 = -hat u W2 W1` and equivariance under permutations.
- Conclude polyhedral characterization via `jointPolyhedron`.
-/

lemma sum_separating (cand : Finset C) {ι : Type*} (s : Finset ι)
    (φ : ι → StrongDual ℝ (ballotSubmodule cand))
    (S1 S2 : Set (ballotSubmodule cand))
    (hpos : ∀ i ∈ s, ∀ v ∈ S1, 0 ≤ φ i v)
    (hneg : ∀ i ∈ s, ∀ v ∈ S2, φ i v ≤ 0) :
    (∀ v ∈ S1, 0 ≤ Finset.sum s (fun i => φ i v)) ∧
      (∀ v ∈ S2, Finset.sum s (fun i => φ i v) ≤ 0) := by
  classical
  constructor
  · intro v hv
    have hpos' : ∀ i ∈ s, 0 ≤ φ i v := by
      intro i hi
      exact hpos i hi v hv
    have hsum : 0 ≤ Finset.sum s (fun i => φ i v) := by
      exact Finset.sum_nonneg hpos'
    simpa using hsum
  · intro v hv
    have hneg' : ∀ i ∈ s, φ i v ≤ 0 := by
      intro i hi
      exact hneg i hi v hv
    have hsum : Finset.sum s (fun i => φ i v) ≤ 0 := by
      exact Finset.sum_nonpos hneg'
    simpa using hsum

lemma hyperplanes (f : Rule ℕ C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      (∀ W1 W2 : Finset C, W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k → W1 ≠ W2 →
        (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ u W1 W2 v) ∧
          (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, u W1 W2 v ≤ 0) ∧ u W1 W2 ≠ 0) ∧
      (∀ W1 W2 : Finset C, u W1 W2 = -u W2 W1) ∧
      (∀ W1 ∈ CommitteesC cand k,
        winnerRegionRealHatC_sub f cand W1 hne =
          {v : ballotSubmodule cand |
            ∀ W2 ∈ CommitteesC cand k, W2 ≠ W1 → 0 ≤ u W1 W2 v}) := by
  classical
  let u0 : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand) :=
    fun W1 W2 =>
      if hW1 : W1 ∈ CommitteesC cand k then
        if hW2 : W2 ∈ CommitteesC cand k then
          if hneq : W1 = W2 then 0
          else
            Classical.choose
              (jointHyperplane (f := f) (k := k) (cand := cand) (W1 := W1) (W2 := W2)
                (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
                (hwf := hwf) (hnon := hnon) (hW1 := hW1) (hW2 := hW2) (hneq := hneq))
        else 0
      else 0
  have hu0_sep :
      ∀ {W1 W2 : Finset C} (hW1 : W1 ∈ CommitteesC cand k) (hW2 : W2 ∈ CommitteesC cand k)
        (hneq : W1 ≠ W2),
        (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ u0 W1 W2 v) ∧
          (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, u0 W1 W2 v ≤ 0) ∧ u0 W1 W2 ≠ 0 := by
    intro W1 W2 hW1 hW2 hneq
    have hchoice :=
      Classical.choose_spec
        (jointHyperplane (f := f) (k := k) (cand := cand) (W1 := W1) (W2 := W2)
          (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
          (hwf := hwf) (hnon := hnon) (hW1 := hW1) (hW2 := hW2) (hneq := hneq))
    simpa [u0, hW1, hW2, hneq] using hchoice
  let u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand) :=
    fun W1 W2 => u0 W1 W2 - u0 W2 W1
  have hu_sep :
      ∀ W1 W2 : Finset C, W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k → W1 ≠ W2 →
        (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ u W1 W2 v) ∧
          (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, u W1 W2 v ≤ 0) ∧ u W1 W2 ≠ 0 := by
    intro W1 W2 hW1 hW2 hneq
    have h12 := hu0_sep (hW1 := hW1) (hW2 := hW2) (hneq := hneq)
    have h21 := hu0_sep (hW1 := hW2) (hW2 := hW1) (hneq := hneq.symm)
    constructor
    · intro v hv
      have hpos : 0 ≤ u0 W1 W2 v := h12.1 v hv
      have hneg : u0 W2 W1 v ≤ 0 := h21.2.1 v hv
      have : 0 ≤ u0 W1 W2 v - u0 W2 W1 v := by linarith
      simpa [u] using this
    · constructor
      · intro v hv
        have hneg : u0 W1 W2 v ≤ 0 := h12.2.1 v hv
        have hpos : 0 ≤ u0 W2 W1 v := h21.1 v hv
        have : u0 W1 W2 v - u0 W2 W1 v ≤ 0 := by linarith
        simpa [u] using this
      · intro hzero
        have hzero' : u0 W1 W2 - u0 W2 W1 = 0 := by simpa [u] using hzero
        have hEq : u0 W1 W2 = u0 W2 W1 := sub_eq_zero.mp hzero'
        rcases
            (winnerRegionRealHatC_sub_interior_nonempty (f := f) (k := k) (cand := cand)
              (W := W1) (hne := hne) (hwf := hwf) (hanon := hanon) (hcons := hcons)
              (hneu := hneu) (hbc := hbc) hW1) with
          ⟨x, hx⟩
        have hx' :
            x ∈ interior {v : ballotSubmodule cand | 0 ≤ u0 W1 W2 v} := by
          have hsubset :
              winnerRegionRealHatC_sub f cand W1 hne ⊆
                {v : ballotSubmodule cand | 0 ≤ u0 W1 W2 v} := by
            intro v hv
            exact h12.1 v hv
          have hmono :
              interior (winnerRegionRealHatC_sub f cand W1 hne) ⊆
                interior {v : ballotSubmodule cand | 0 ≤ u0 W1 W2 v} :=
            interior_mono hsubset
          exact hmono hx
        have hxpos :
            0 < u0 W1 W2 x :=
          mem_interior_halfspace_pos (cand := cand) (φ := u0 W1 W2) (hφ := h12.2.2) hx'
        have hxmem : x ∈ winnerRegionRealHatC_sub f cand W1 hne := interior_subset hx
        have hxle : u0 W2 W1 x ≤ 0 := h21.2.1 x hxmem
        have hxle' : u0 W1 W2 x ≤ 0 := by simpa [hEq] using hxle
        exact (not_lt_of_ge hxle' hxpos).elim
  refine ⟨u, hu_sep, ?_, ?_⟩
  · intro W1 W2
    ext v
    change u0 W1 W2 v - u0 W2 W1 v = -(u0 W2 W1 v - u0 W1 W2 v)
    ring
  · intro W1 hW1
    exact
      jointPolyhedron (f := f) (k := k) (cand := cand) (hne := hne) (hanon := hanon)
        (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) (u := u) hu_sep W1 hW1

end DongLederer
