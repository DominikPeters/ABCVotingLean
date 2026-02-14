import ABCVoting.Characterizations.DongLederer.HyperplaneSeparation

namespace DongLederer

open Profile
open scoped BigOperators

variable {C : Type*} [DecidableEq C]

abbrev CandSubtype (cand : Finset C) := {x : C // x ∈ cand}

noncomputable def liftCandPerm (cand : Finset C) (σ : Equiv.Perm (CandSubtype cand)) :
    Equiv.Perm C :=
  Equiv.Perm.ofSubtype (p := fun x : C => x ∈ cand) σ

lemma liftCandPerm_image (cand : Finset C) (σ : Equiv.Perm (CandSubtype cand)) :
    cand.image (liftCandPerm cand σ) = cand := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact (Equiv.Perm.ofSubtype_apply_mem_iff_mem (p := fun z : C => z ∈ cand) σ y).2 hy
  · intro hx
    refine Finset.mem_image.mpr ?_
    refine ⟨(liftCandPerm cand σ).symm x, ?_, by simp⟩
    exact (Equiv.Perm.ofSubtype_apply_mem_iff_mem (p := fun z : C => z ∈ cand) σ.symm x).2 hx

lemma liftCandPerm_one (cand : Finset C) :
    liftCandPerm cand (1 : Equiv.Perm (CandSubtype cand)) = 1 := by
  ext x
  by_cases hx : x ∈ cand <;> simp [liftCandPerm]

lemma liftCandPerm_mul (cand : Finset C) (ρ σ : Equiv.Perm (CandSubtype cand)) :
    liftCandPerm cand (ρ * σ) = liftCandPerm cand ρ * liftCandPerm cand σ := by
  ext x
  by_cases hx : x ∈ cand <;> simp [liftCandPerm]

lemma liftCandPerm_symm (cand : Finset C) (σ : Equiv.Perm (CandSubtype cand)) :
    liftCandPerm cand σ.symm = (liftCandPerm cand σ).symm := by
  have hmul1 :
      liftCandPerm cand σ.symm * liftCandPerm cand σ = 1 := by
    calc
      liftCandPerm cand σ.symm * liftCandPerm cand σ =
          liftCandPerm cand (σ.symm * σ) := by
            simpa using (liftCandPerm_mul (cand := cand) (ρ := σ.symm) (σ := σ)).symm
      _ = liftCandPerm cand 1 := by simp
      _ = 1 := liftCandPerm_one cand
  have hmul2 : (liftCandPerm cand σ).symm * liftCandPerm cand σ = 1 := by simp
  have hEq :
      liftCandPerm cand σ.symm * liftCandPerm cand σ =
        (liftCandPerm cand σ).symm * liftCandPerm cand σ := by
    simpa [hmul1, hmul2]
  exact mul_right_cancel hEq

lemma liftCandPerm_image_symm (cand : Finset C) (σ : Equiv.Perm (CandSubtype cand)) :
    cand.image (liftCandPerm cand σ).symm = cand := by
  have h := congrArg (Finset.image (liftCandPerm cand σ).symm) (liftCandPerm_image cand σ)
  simpa [Finset.image_image, Function.comp] using h.symm

lemma permuteStrongDual_one (cand : Finset C)
    (φ : StrongDual ℝ (ballotSubmodule cand)) :
    permuteStrongDual cand (1 : Equiv.Perm C) (by simp) φ = φ := by
  ext v
  change
      φ
        (permuteVectorR_sub_linear (cand := cand) (τ := (1 : Equiv.Perm C)) (by simp) v) =
      φ v
  congr 1
  ext A
  simp [permuteVectorR_sub_linear, permuteVectorR]

lemma permuteCommittee_mem_CommitteesC_lift (cand : Finset C) (k : ℕ)
    (σ : Equiv.Perm (CandSubtype cand)) {W : Finset C}
    (hW : W ∈ CommitteesC cand k) :
    permuteCommittee (liftCandPerm cand σ) W ∈ CommitteesC cand k := by
  classical
  rcases (mem_CommitteesC_iff (cand := cand) (W := W) (k := k)).1 hW with ⟨hsub, hcard⟩
  have hsub' : permuteCommittee (liftCandPerm cand σ) W ⊆ cand := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyW, rfl⟩
    have hyCand : y ∈ cand := hsub hyW
    exact (Equiv.Perm.ofSubtype_apply_mem_iff_mem (p := fun z : C => z ∈ cand) σ y).2 hyCand
  have hcard' : (permuteCommittee (liftCandPerm cand σ) W).card = k := by
    calc
      (permuteCommittee (liftCandPerm cand σ) W).card = W.card := by
        simpa [permuteCommittee] using
          Finset.card_image_of_injective (s := W) (f := liftCandPerm cand σ)
            (liftCandPerm cand σ).injective
      _ = k := hcard
  exact (mem_CommitteesC_iff (cand := cand) (W := permuteCommittee (liftCandPerm cand σ) W)
    (k := k)).2 ⟨hsub', hcard'⟩

lemma permuteCommittee_ne_lift (cand : Finset C) (σ : Equiv.Perm (CandSubtype cand))
    {W1 W2 : Finset C} (hneq : W1 ≠ W2) :
    permuteCommittee (liftCandPerm cand σ) W1 ≠ permuteCommittee (liftCandPerm cand σ) W2 := by
  intro hEq
  apply hneq
  have h := congrArg (permuteCommittee (liftCandPerm cand σ).symm) hEq
  simpa [permuteCommittee, Finset.image_image, Function.comp] using h

lemma separator_transport_lift (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hsep :
      ∀ W1 W2 : Finset C, W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k → W1 ≠ W2 →
        (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ u W1 W2 v) ∧
          (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, u W1 W2 v ≤ 0))
    {W1 W2 : Finset C} (hW1 : W1 ∈ CommitteesC cand k) (hW2 : W2 ∈ CommitteesC cand k)
    (hneq : W1 ≠ W2) (σ : Equiv.Perm (CandSubtype cand)) :
    let τ := liftCandPerm cand σ
    (∀ v ∈ winnerRegionRealHatC_sub f cand (permuteCommittee τ W1) hne,
      0 ≤ permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ)) (u W1 W2) v) ∧
    (∀ v ∈ winnerRegionRealHatC_sub f cand (permuteCommittee τ W2) hne,
      permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ)) (u W1 W2) v ≤ 0) := by
  let τ : Equiv.Perm C := liftCandPerm cand σ
  have hsepW := hsep W1 W2 hW1 hW2 hneq
  simpa [τ] using
    (jointEasySymmetry (f := f) (k := k) (cand := cand) (W1 := W1) (W2 := W2)
      (W1' := permuteCommittee τ W1) (W2' := permuteCommittee τ W2)
      (hne := hne) (_hanon := hanon) (_hcons := hcons) (hneu := hneu)
      (_hbc := hbc) (_hwf := hwf) (τ := τ)
      (hCand := liftCandPerm_image (cand := cand) (σ := σ)) (hτW1 := rfl) (hτW2 := rfl)
      (u := u W1 W2) hsepW.1 hsepW.2)

lemma averaged_lift_equivariant (cand : Finset C)
    (u0 : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (W1 W2 : Finset C) (σ0 : Equiv.Perm (CandSubtype cand)) :
    let τ := liftCandPerm cand σ0
    let u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand) :=
      fun W1 W2 =>
        ∑ σ : Equiv.Perm (CandSubtype cand),
          permuteStrongDual cand (liftCandPerm cand σ)
            (liftCandPerm_image (cand := cand) (σ := σ))
            (u0 (permuteCommittee (liftCandPerm cand σ).symm W1)
                (permuteCommittee (liftCandPerm cand σ).symm W2))
    u (permuteCommittee τ W1) (permuteCommittee τ W2) =
      permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ0)) (u W1 W2) := by
  classical
  intro τ u
  ext v
  have hsum :=
    Fintype.sum_equiv (e := Equiv.mulLeft σ0.symm)
      (f := fun ρ : Equiv.Perm (CandSubtype cand) =>
        (u0
          (permuteCommittee (liftCandPerm cand ρ).symm (permuteCommittee τ W1))
          (permuteCommittee (liftCandPerm cand ρ).symm (permuteCommittee τ W2)))
          ⟨permuteVectorR (liftCandPerm cand ρ).symm (v : VectorR C), by
            have h := IsBallotVector.permuteR (cand := cand)
              (τ := (liftCandPerm cand ρ).symm)
              (v := (v : VectorR C)) v.property
            simpa [liftCandPerm_image_symm] using h⟩)
      (g := fun ρ : Equiv.Perm (CandSubtype cand) =>
        (u0 (permuteCommittee (liftCandPerm cand ρ).symm W1)
            (permuteCommittee (liftCandPerm cand ρ).symm W2))
          ⟨permuteVectorR (liftCandPerm cand ρ).symm (permuteVectorR τ.symm (v : VectorR C)), by
            have h1 := IsBallotVector.permuteR (cand := cand) (τ := τ.symm)
              (v := (v : VectorR C)) v.property
            have h1' : IsBallotVector cand (permuteVectorR τ.symm (v : VectorR C)) := by
              simpa [τ, liftCandPerm_image_symm] using h1
            have h2 := IsBallotVector.permuteR (cand := cand)
              (τ := (liftCandPerm cand ρ).symm)
              (v := permuteVectorR τ.symm (v : VectorR C)) h1'
            simpa [liftCandPerm_image_symm] using h2⟩)
      (h := by
        intro ρ
        have hperm :
            (Equiv.symm τ * liftCandPerm cand ρ).symm =
              (liftCandPerm cand (σ0.symm * ρ)).symm := by
          subst τ
          simp [liftCandPerm_mul, liftCandPerm_symm]
        have hcommW1' :
            permuteCommittee (liftCandPerm cand ρ).symm (permuteCommittee τ W1) =
              permuteCommittee (Equiv.symm τ * liftCandPerm cand ρ).symm W1 := by
          change Finset.image (liftCandPerm cand ρ).symm (Finset.image τ W1) =
            Finset.image ((Equiv.symm τ * liftCandPerm cand ρ).symm) W1
          rw [Finset.image_image]
          rfl
        have hcommW1 :
            permuteCommittee (liftCandPerm cand ρ).symm (permuteCommittee τ W1) =
              permuteCommittee (liftCandPerm cand (σ0.symm * ρ)).symm W1 := by
          simpa [hperm] using hcommW1'
        have hcommW2' :
            permuteCommittee (liftCandPerm cand ρ).symm (permuteCommittee τ W2) =
              permuteCommittee (Equiv.symm τ * liftCandPerm cand ρ).symm W2 := by
          change Finset.image (liftCandPerm cand ρ).symm (Finset.image τ W2) =
            Finset.image ((Equiv.symm τ * liftCandPerm cand ρ).symm) W2
          rw [Finset.image_image]
          rfl
        have hcommW2 :
            permuteCommittee (liftCandPerm cand ρ).symm (permuteCommittee τ W2) =
              permuteCommittee (liftCandPerm cand (σ0.symm * ρ)).symm W2 := by
          simpa [hperm] using hcommW2'
        have hcommV' :
            permuteVectorR (liftCandPerm cand ρ).symm (v : VectorR C) =
              permuteVectorR (Equiv.symm τ * liftCandPerm cand ρ).symm
                (permuteVectorR τ.symm (v : VectorR C)) := by
          funext A
          simp [permuteVectorR, Finset.image_image]
          have hcomp : τ ∘ Equiv.symm τ ∘ liftCandPerm cand ρ = liftCandPerm cand ρ := by
            funext x
            simp
          simpa [hcomp]
        have hcommV :
            permuteVectorR (liftCandPerm cand ρ).symm (v : VectorR C) =
              permuteVectorR (liftCandPerm cand (σ0.symm * ρ)).symm
                (permuteVectorR τ.symm (v : VectorR C)) := by
          simpa [hperm] using hcommV'
        simpa [hcommW1, hcommW2, hcommV])
  simpa [u, τ, permuteStrongDual, permuteVectorR_sub_linear, permuteVectorR, permuteCommittee,
    Finset.image_image, Function.comp] using hsum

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

lemma hyperplanes (f : Rule C) (k : ℕ) (cand : Finset C)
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
              (W := W1) (hne := hne) (hwf := hwf) (hneu := hneu) (hbc := hbc) hW1) with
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

lemma hyperplanes_averaged_sep_antisym (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      (∀ W1 W2 : Finset C, W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k → W1 ≠ W2 →
        (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ u W1 W2 v) ∧
          (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, u W1 W2 v ≤ 0) ∧ u W1 W2 ≠ 0) ∧
      (∀ W1 W2 : Finset C, u W1 W2 = -u W2 W1) ∧
      (∀ W1 W2 : Finset C, ∀ σ : Equiv.Perm (CandSubtype cand),
        let τ := liftCandPerm cand σ
        u (permuteCommittee τ W1) (permuteCommittee τ W2) =
          permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ)) (u W1 W2)) := by
  classical
  rcases hyperplanes (f := f) (k := k) (cand := cand) (hne := hne) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) (hnon := hnon) with
    ⟨u0, hsep0, hsym0, _hpoly0⟩
  let hsep0' :
      ∀ W1 W2 : Finset C, W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k → W1 ≠ W2 →
        (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ u0 W1 W2 v) ∧
          (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, u0 W1 W2 v ≤ 0) := by
    intro W1 W2 hW1 hW2 hneq
    exact ⟨(hsep0 W1 W2 hW1 hW2 hneq).1, (hsep0 W1 W2 hW1 hW2 hneq).2.1⟩
  let u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand) :=
    fun W1 W2 =>
      ∑ σ : Equiv.Perm (CandSubtype cand),
        permuteStrongDual cand (liftCandPerm cand σ)
          (liftCandPerm_image (cand := cand) (σ := σ))
          (u0 (permuteCommittee (liftCandPerm cand σ).symm W1)
              (permuteCommittee (liftCandPerm cand σ).symm W2))
  refine ⟨u, ?_, ?_, ?_⟩
  · intro W1 W2 hW1 hW2 hneq
    let φ : Equiv.Perm (CandSubtype cand) → StrongDual ℝ (ballotSubmodule cand) :=
      fun σ =>
        permuteStrongDual cand (liftCandPerm cand σ)
          (liftCandPerm_image (cand := cand) (σ := σ))
          (u0 (permuteCommittee (liftCandPerm cand σ).symm W1)
              (permuteCommittee (liftCandPerm cand σ).symm W2))
    have hpos :
        ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (CandSubtype cand))),
          ∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ φ σ v := by
      intro σ _ v hv
      let W1σ : Finset C := permuteCommittee (liftCandPerm cand σ).symm W1
      let W2σ : Finset C := permuteCommittee (liftCandPerm cand σ).symm W2
      have hW1σ : W1σ ∈ CommitteesC cand k :=
        permuteCommittee_mem_CommitteesC_lift (cand := cand) (k := k) (σ := σ.symm) hW1
      have hW2σ : W2σ ∈ CommitteesC cand k :=
        permuteCommittee_mem_CommitteesC_lift (cand := cand) (k := k) (σ := σ.symm) hW2
      have hneqσ : W1σ ≠ W2σ :=
        permuteCommittee_ne_lift (cand := cand) (σ := σ.symm) hneq
      have htrans :=
        separator_transport_lift (f := f) (k := k) (cand := cand) (hne := hne) (hanon := hanon)
          (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) (u := u0) (hsep := hsep0')
          (hW1 := hW1σ) (hW2 := hW2σ) (hneq := hneqσ) (σ := σ)
      have hW1back : permuteCommittee (liftCandPerm cand σ) W1σ = W1 := by
        simpa [W1σ, permuteCommittee, Finset.image_image, Function.comp] using
          (permuteCommittee_symm (τ := (liftCandPerm cand σ).symm) (W := W1))
      have hv' : v ∈ winnerRegionRealHatC_sub f cand (permuteCommittee (liftCandPerm cand σ) W1σ) hne := by
        simpa [hW1back] using hv
      simpa [φ, W1σ, W2σ] using htrans.1 v hv'
    have hneg :
        ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (CandSubtype cand))),
          ∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, φ σ v ≤ 0 := by
      intro σ _ v hv
      let W1σ : Finset C := permuteCommittee (liftCandPerm cand σ).symm W1
      let W2σ : Finset C := permuteCommittee (liftCandPerm cand σ).symm W2
      have hW1σ : W1σ ∈ CommitteesC cand k :=
        permuteCommittee_mem_CommitteesC_lift (cand := cand) (k := k) (σ := σ.symm) hW1
      have hW2σ : W2σ ∈ CommitteesC cand k :=
        permuteCommittee_mem_CommitteesC_lift (cand := cand) (k := k) (σ := σ.symm) hW2
      have hneqσ : W1σ ≠ W2σ :=
        permuteCommittee_ne_lift (cand := cand) (σ := σ.symm) hneq
      have htrans :=
        separator_transport_lift (f := f) (k := k) (cand := cand) (hne := hne) (hanon := hanon)
          (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) (u := u0) (hsep := hsep0')
          (hW1 := hW1σ) (hW2 := hW2σ) (hneq := hneqσ) (σ := σ)
      have hW2back : permuteCommittee (liftCandPerm cand σ) W2σ = W2 := by
        simpa [W2σ, permuteCommittee, Finset.image_image, Function.comp] using
          (permuteCommittee_symm (τ := (liftCandPerm cand σ).symm) (W := W2))
      have hv' : v ∈ winnerRegionRealHatC_sub f cand (permuteCommittee (liftCandPerm cand σ) W2σ) hne := by
        simpa [hW2back] using hv
      simpa [φ, W1σ, W2σ] using htrans.2 v hv'
    have hsum :=
      sum_separating (cand := cand) (s := Finset.univ) (φ := φ)
        (S1 := winnerRegionRealHatC_sub f cand W1 hne) (S2 := winnerRegionRealHatC_sub f cand W2 hne)
        hpos hneg
    refine ⟨?_, ?_, ?_⟩
    · simpa [u, φ] using hsum.1
    · simpa [u, φ] using hsum.2
    · intro hzero
      have h12 := hsep0 W1 W2 hW1 hW2 hneq
      rcases
          (winnerRegionRealHatC_sub_interior_nonempty (f := f) (k := k) (cand := cand)
            (W := W1) (hne := hne) (hwf := hwf) (hneu := hneu) (hbc := hbc) hW1) with
        ⟨x, hx⟩
      have hxmem : x ∈ winnerRegionRealHatC_sub f cand W1 hne := interior_subset hx
      have hsubset :
          winnerRegionRealHatC_sub f cand W1 hne ⊆
            {v : ballotSubmodule cand | 0 ≤ u0 W1 W2 v} := by
        intro v hv
        exact h12.1 v hv
      have hx' :
          x ∈ interior {v : ballotSubmodule cand | 0 ≤ u0 W1 W2 v} :=
        interior_mono hsubset hx
      have hxpos0 :
          0 < u0 W1 W2 x :=
        mem_interior_halfspace_pos (cand := cand) (φ := u0 W1 W2) (hφ := h12.2.2) hx'
      let σid : Equiv.Perm (CandSubtype cand) := 1
      have hφid_x : φ σid x = u0 W1 W2 x := by
        simp [σid, φ, liftCandPerm_one, permuteStrongDual_one, permuteCommittee]
      let s : Finset (Equiv.Perm (CandSubtype cand)) := Finset.univ.erase σid
      have hsum_nonneg :
          0 ≤ Finset.sum s (fun σ => φ σ x) := by
        refine Finset.sum_nonneg ?_
        intro σ hσ
        exact hpos σ (by simp) x hxmem
      have hsum_split :
          (∑ σ : Equiv.Perm (CandSubtype cand), φ σ x) =
            φ σid x + Finset.sum s (fun σ => φ σ x) := by
        simpa [s, add_comm] using
          (Finset.sum_eq_add_sum_diff_singleton
            (s := (Finset.univ : Finset (Equiv.Perm (CandSubtype cand))))
            (i := σid) (h := Finset.mem_univ σid) (f := fun σ => φ σ x))
      have hsum_pos : 0 < ∑ σ : Equiv.Perm (CandSubtype cand), φ σ x := by
        have hφid_pos : 0 < φ σid x := by
          simpa [hφid_x] using hxpos0
        have :
            0 < φ σid x + Finset.sum s (fun σ => φ σ x) := by
          linarith
        simpa [hsum_split] using this
      have hux_pos : 0 < u W1 W2 x := by
        simpa [u, φ] using hsum_pos
      have hux_zero : u W1 W2 x = 0 := by
        simpa using congrArg (fun ψ => ψ x) hzero
      exact (ne_of_gt hux_pos) hux_zero
  · intro W1 W2
    ext v
    let φ : Equiv.Perm (CandSubtype cand) → StrongDual ℝ (ballotSubmodule cand) :=
      fun σ =>
        permuteStrongDual cand (liftCandPerm cand σ)
          (liftCandPerm_image (cand := cand) (σ := σ))
          (u0 (permuteCommittee (liftCandPerm cand σ).symm W1)
              (permuteCommittee (liftCandPerm cand σ).symm W2))
    let ψ : Equiv.Perm (CandSubtype cand) → StrongDual ℝ (ballotSubmodule cand) :=
      fun σ =>
        permuteStrongDual cand (liftCandPerm cand σ)
          (liftCandPerm_image (cand := cand) (σ := σ))
          (u0 (permuteCommittee (liftCandPerm cand σ).symm W2)
              (permuteCommittee (liftCandPerm cand σ).symm W1))
    have hφψ : ∀ σ, φ σ = -ψ σ := by
      intro σ
      have hbase :
          u0 (permuteCommittee (liftCandPerm cand σ).symm W1)
              (permuteCommittee (liftCandPerm cand σ).symm W2) =
            -u0 (permuteCommittee (liftCandPerm cand σ).symm W2)
                (permuteCommittee (liftCandPerm cand σ).symm W1) :=
        hsym0 _ _
      have hperm :=
        congrArg
          (fun t =>
            permuteStrongDual cand (liftCandPerm cand σ)
              (liftCandPerm_image (cand := cand) (σ := σ)) t) hbase
      simpa [φ, ψ] using hperm
    calc
      u W1 W2 v = (∑ σ : Equiv.Perm (CandSubtype cand), φ σ) v := by rfl
      _ = (∑ σ : Equiv.Perm (CandSubtype cand), -ψ σ) v := by
            simp [hφψ]
      _ = (-∑ σ : Equiv.Perm (CandSubtype cand), ψ σ) v := by
            simp [Finset.sum_neg_distrib]
      _ = (-(u W2 W1)) v := by rfl
  · intro W1 W2 σ
    simpa [u] using
      (averaged_lift_equivariant (cand := cand) (u0 := u0) (W1 := W1) (W2 := W2) (σ0 := σ))

lemma hyperplanes_with_lift_transport (f : Rule C) (k : ℕ) (cand : Finset C)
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
            ∀ W2 ∈ CommitteesC cand k, W2 ≠ W1 → 0 ≤ u W1 W2 v}) ∧
      (∀ W1 W2 : Finset C, ∀ σ : Equiv.Perm (CandSubtype cand),
        W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k → W1 ≠ W2 →
          let τ := liftCandPerm cand σ
          (∀ v ∈ winnerRegionRealHatC_sub f cand (permuteCommittee τ W1) hne,
            0 ≤ permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ))
              (u W1 W2) v) ∧
          (∀ v ∈ winnerRegionRealHatC_sub f cand (permuteCommittee τ W2) hne,
            permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ))
              (u W1 W2) v ≤ 0)) := by
  classical
  rcases hyperplanes_averaged_sep_antisym (f := f) (k := k) (cand := cand) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (hnon := hnon) with
    ⟨u, hsep, hsym, _hequiv⟩
  have hpoly :
      ∀ W1 ∈ CommitteesC cand k,
        winnerRegionRealHatC_sub f cand W1 hne =
          {v : ballotSubmodule cand |
            ∀ W2 ∈ CommitteesC cand k, W2 ≠ W1 → 0 ≤ u W1 W2 v} :=
    jointPolyhedron (f := f) (k := k) (cand := cand) (hne := hne) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) (u := u) hsep
  have hsep' :
      ∀ W1 W2 : Finset C, W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k → W1 ≠ W2 →
        (∀ v ∈ winnerRegionRealHatC_sub f cand W1 hne, 0 ≤ u W1 W2 v) ∧
          (∀ v ∈ winnerRegionRealHatC_sub f cand W2 hne, u W1 W2 v ≤ 0) := by
    intro W1 W2 hW1 hW2 hneq
    exact ⟨(hsep W1 W2 hW1 hW2 hneq).1, (hsep W1 W2 hW1 hW2 hneq).2.1⟩
  refine ⟨u, hsep, hsym, hpoly, ?_⟩
  intro W1 W2 σ hW1 hW2 hneq
  exact
    separator_transport_lift (f := f) (k := k) (cand := cand) (hne := hne) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) (u := u) (hsep := hsep')
      (hW1 := hW1) (hW2 := hW2) (hneq := hneq) (σ := σ)

lemma hyperplanes_with_lift_equivariance (f : Rule C) (k : ℕ) (cand : Finset C)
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
            ∀ W2 ∈ CommitteesC cand k, W2 ≠ W1 → 0 ≤ u W1 W2 v}) ∧
      (∀ W1 W2 : Finset C, ∀ σ : Equiv.Perm (CandSubtype cand),
        let τ := liftCandPerm cand σ
        u (permuteCommittee τ W1) (permuteCommittee τ W2) =
          permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ)) (u W1 W2)) := by
  rcases hyperplanes_averaged_sep_antisym (f := f) (k := k) (cand := cand) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (hnon := hnon) with
    ⟨u, hsep, hsym, hequiv⟩
  have hpoly :
      ∀ W1 ∈ CommitteesC cand k,
        winnerRegionRealHatC_sub f cand W1 hne =
          {v : ballotSubmodule cand |
            ∀ W2 ∈ CommitteesC cand k, W2 ≠ W1 → 0 ≤ u W1 W2 v} :=
    jointPolyhedron (f := f) (k := k) (cand := cand) (hne := hne) (hanon := hanon)
      (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf) (u := u) hsep
  exact ⟨u, hsep, hsym, hpoly, hequiv⟩

end DongLederer
