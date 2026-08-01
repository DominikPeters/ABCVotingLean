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
      _ = liftCandPerm cand 1 := by simp [pull_end]
      _ = 1 := liftCandPerm_one cand
  have hmul2 : (liftCandPerm cand σ).symm * liftCandPerm cand σ = 1 := by simp [pull_end]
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
  simp [permuteVectorR_sub_linear, permuteVectorR, pull_end]

lemma permuteStrongDual_apply_permuteVectorR (cand : Finset C)
    (τ : Equiv.Perm C) (hCand : cand.image τ = cand)
    (φ : StrongDual ℝ (ballotSubmodule cand)) (v : ballotSubmodule cand) :
    permuteStrongDual cand τ hCand φ
      ⟨permuteVectorR τ (v : VectorR C), by
        have h := IsBallotVector.permuteR (cand := cand) (τ := τ)
          (v := (v : VectorR C)) v.property
        simpa [ballotSubmodule, hCand] using h⟩
      = φ v := by
  simp [permuteStrongDual, permuteVectorR_sub_linear, permuteVectorR_symm]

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

lemma permuteCommittee_sdiff (τ : Equiv.Perm C) (W1 W2 : Finset C) :
    permuteCommittee τ W1 \ permuteCommittee τ W2 =
      permuteCommittee τ (W1 \ W2) := by
  simpa [permuteCommittee] using
    (Finset.image_sdiff (s := W1) (t := W2) (f := τ) τ.injective).symm

lemma card_sdiff_permuteCommittee (τ : Equiv.Perm C) (W1 W2 : Finset C) :
    (permuteCommittee τ W1 \ permuteCommittee τ W2).card = (W1 \ W2).card := by
  rw [permuteCommittee_sdiff]
  simpa [permuteCommittee] using
    Finset.card_image_of_injective (s := W1 \ W2) (f := τ) τ.injective

lemma card_inter_eq_of_card_sdiff_eq
    (W1 W2 W1' W2' : Finset C)
    (hcard : W1.card = W1'.card)
    (hsdiff : (W1 \ W2).card = (W1' \ W2').card) :
    (W1 ∩ W2).card = (W1' ∩ W2').card := by
  have h1 := Finset.card_sdiff_add_card_inter W1 W2
  have h2 := Finset.card_sdiff_add_card_inter W1' W2'
  omega

lemma card_sdiff_eq_of_mem_CommitteesC (cand : Finset C) (k : ℕ)
    {W1 W2 : Finset C} (hW1 : W1 ∈ CommitteesC cand k) (hW2 : W2 ∈ CommitteesC cand k) :
    (W1 \ W2).card = (W2 \ W1).card := by
  rcases (mem_CommitteesC_iff (cand := cand) (W := W1) (k := k)).1 hW1 with ⟨_, hcard1⟩
  rcases (mem_CommitteesC_iff (cand := cand) (W := W2) (k := k)).1 hW2 with ⟨_, hcard2⟩
  have h1 := Finset.card_sdiff_add_card_inter W1 W2
  have h2 := Finset.card_sdiff_add_card_inter W2 W1
  have hinter : (W1 ∩ W2).card = (W2 ∩ W1).card := by
    simp [Finset.inter_comm]
  omega

lemma card_inter_eq_of_mem_CommitteesC_card_sdiff_eq (cand : Finset C) (k : ℕ)
    {W1 W2 W1' W2' : Finset C}
    (hW1 : W1 ∈ CommitteesC cand k) (hW1' : W1' ∈ CommitteesC cand k)
    (hsdiff : (W1 \ W2).card = (W1' \ W2').card) :
    (W1 ∩ W2).card = (W1' ∩ W2').card := by
  have hcard : W1.card = W1'.card := by
    rcases (mem_CommitteesC_iff (cand := cand) (W := W1) (k := k)).1 hW1 with ⟨_, hcard1⟩
    rcases (mem_CommitteesC_iff (cand := cand) (W := W1') (k := k)).1 hW1' with ⟨_, hcard1'⟩
    omega
  exact card_inter_eq_of_card_sdiff_eq (W1 := W1) (W2 := W2) (W1' := W1') (W2' := W2')
    hcard hsdiff

lemma permuteCommittee_mem_CommitteesC_of_image
    (cand : Finset C) (k : ℕ) (τ : Equiv.Perm C) (hCand : cand.image τ = cand)
    {W : Finset C} (hW : W ∈ CommitteesC cand k) :
    permuteCommittee τ W ∈ CommitteesC cand k := by
  rcases (mem_CommitteesC_iff (cand := cand) (W := W) (k := k)).1 hW with ⟨hsub, hcard⟩
  have hsub' : permuteCommittee τ W ⊆ cand := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyW, rfl⟩
    have hyCand : y ∈ cand := hsub hyW
    have : τ y ∈ cand.image τ := Finset.mem_image_of_mem τ hyCand
    simpa [hCand] using this
  have hcard' : (permuteCommittee τ W).card = k := by
    calc
      (permuteCommittee τ W).card = W.card := by
        simpa [permuteCommittee] using
          Finset.card_image_of_injective (s := W) (f := τ) τ.injective
      _ = k := hcard
  exact (mem_CommitteesC_iff (cand := cand) (W := permuteCommittee τ W) (k := k)).2 ⟨hsub', hcard'⟩

lemma permuteCommittee_inter (τ : Equiv.Perm C) (A B : Finset C) :
    permuteCommittee τ A ∩ permuteCommittee τ B = permuteCommittee τ (A ∩ B) := by
  simpa [permuteCommittee] using
    (Finset.image_inter (f := τ) (s₁ := A) (s₂ := B) τ.injective).symm

lemma card_inter_permuteCommittee (τ : Equiv.Perm C) (A B : Finset C) :
    (permuteCommittee τ A ∩ permuteCommittee τ B).card = (A ∩ B).card := by
  rw [permuteCommittee_inter]
  simpa [permuteCommittee] using
    Finset.card_image_of_injective (s := A ∩ B) (f := τ) τ.injective

noncomputable def ballotUnit (_cand A : Finset C) : VectorR C :=
  fun B => if B = A then 1 else 0

lemma ballotUnit_isBallotVector (cand A : Finset C) (hA : A ∈ ballotSpaceC cand) :
    IsBallotVector cand (ballotUnit cand A) := by
  intro B hB
  by_cases hBA : B = A
  · subst hBA
    exact (hB hA).elim
  · simp [ballotUnit, hBA]

noncomputable def ballotUnitSub (cand A : Finset C) (hA : A ∈ ballotSpaceC cand) :
    ballotSubmodule cand :=
  ⟨ballotUnit cand A, ballotUnit_isBallotVector (cand := cand) (A := A) hA⟩

lemma permuteVectorR_ballotUnit (cand A : Finset C) (τ : Equiv.Perm C) :
    permuteVectorR τ (ballotUnit cand A) =
      ballotUnit (cand.image τ) (permuteCommittee τ A) := by
  funext B
  by_cases h : B.image τ.symm = A
  · have h' : B = permuteCommittee τ A := by
      have h'' := congrArg (Finset.image τ) h
      simpa [permuteCommittee, Finset.image_image, Function.comp] using h''
    have himage : (permuteCommittee τ A).image τ.symm = A := by
      simp [permuteCommittee, Finset.image_image]
    simp [permuteVectorR, ballotUnit, h', himage]
  · have h' : B ≠ permuteCommittee τ A := by
      intro hEq
      apply h
      simpa [hEq, permuteCommittee, Finset.image_image, Function.comp]
    simp [permuteVectorR, ballotUnit, h, h']

lemma mem_ballotSpaceC_permuteCommittee_lift (cand A : Finset C)
    (σ : Equiv.Perm (CandSubtype cand)) (hA : A ∈ ballotSpaceC cand) :
    permuteCommittee (liftCandPerm cand σ) A ∈ ballotSpaceC cand := by
  let τ : Equiv.Perm C := liftCandPerm cand σ
  have hτ : cand.image τ = cand := by
    simpa [τ] using liftCandPerm_image (cand := cand) (σ := σ)
  exact
    (mem_ballotSpaceC_iff_image (cand := cand) (A := permuteCommittee τ A)
      (τ := τ) (hCand := hτ)).2 (by
        simpa [permuteCommittee, Finset.image_image] using hA)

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
            simpa [ballotSubmodule, liftCandPerm_image_symm] using h⟩)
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
            simpa [ballotSubmodule, liftCandPerm_image_symm] using h2⟩)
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

lemma lift_equivariance_apply (cand : Finset C)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hequiv :
      ∀ W1 W2 : Finset C, ∀ σ : Equiv.Perm (CandSubtype cand),
        let τ := liftCandPerm cand σ
        u (permuteCommittee τ W1) (permuteCommittee τ W2) =
          permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ)) (u W1 W2))
    (W1 W2 : Finset C) (σ : Equiv.Perm (CandSubtype cand)) (v : ballotSubmodule cand) :
    let τ := liftCandPerm cand σ
    u (permuteCommittee τ W1) (permuteCommittee τ W2)
      ⟨permuteVectorR τ (v : VectorR C), by
        have h := IsBallotVector.permuteR (cand := cand) (τ := τ)
          (v := (v : VectorR C)) v.property
        have hτ : cand.image τ = cand := by
          simpa [τ] using liftCandPerm_image (cand := cand) (σ := σ)
        simpa [ballotSubmodule, hτ] using h⟩
      = u W1 W2 v := by
  intro τ
  have hτ : cand.image τ = cand := by
    simpa [τ] using liftCandPerm_image (cand := cand) (σ := σ)
  let w : ballotSubmodule cand :=
    ⟨permuteVectorR τ (v : VectorR C), by
      have h := IsBallotVector.permuteR (cand := cand) (τ := τ)
        (v := (v : VectorR C)) v.property
      simpa [ballotSubmodule, hτ] using h⟩
  have hEq := congrArg (fun ψ => ψ w) (hequiv W1 W2 σ)
  have hPerm :
      permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ)) (u W1 W2) w =
        u W1 W2 v := by
    simpa [τ, w] using
      (permuteStrongDual_apply_permuteVectorR (cand := cand) (τ := τ)
        (hCand := liftCandPerm_image (cand := cand) (σ := σ)) (φ := u W1 W2) (v := v))
  exact hEq.trans hPerm

lemma lift_equivariance_apply_ballotUnit (cand : Finset C)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hequiv :
      ∀ W1 W2 : Finset C, ∀ σ : Equiv.Perm (CandSubtype cand),
        let τ := liftCandPerm cand σ
        u (permuteCommittee τ W1) (permuteCommittee τ W2) =
          permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ)) (u W1 W2))
    (W1 W2 A : Finset C) (σ : Equiv.Perm (CandSubtype cand)) (hA : A ∈ ballotSpaceC cand) :
    let τ := liftCandPerm cand σ
    u (permuteCommittee τ W1) (permuteCommittee τ W2)
      (ballotUnitSub cand (permuteCommittee τ A)
        (mem_ballotSpaceC_permuteCommittee_lift (cand := cand) (A := A) (σ := σ) hA))
      = u W1 W2 (ballotUnitSub cand A hA) := by
  intro τ
  have hτ : cand.image τ = cand := by
    simpa [τ] using liftCandPerm_image (cand := cand) (σ := σ)
  have hAτ : permuteCommittee τ A ∈ ballotSpaceC cand :=
    mem_ballotSpaceC_permuteCommittee_lift (cand := cand) (A := A) (σ := σ) hA
  have hmain :
      u (permuteCommittee τ W1) (permuteCommittee τ W2)
        (⟨permuteVectorR τ ((ballotUnitSub cand A hA : ballotSubmodule cand) : VectorR C), by
          have h := IsBallotVector.permuteR (cand := cand) (τ := τ)
            (v := ((ballotUnitSub cand A hA : ballotSubmodule cand) : VectorR C))
            (ballotUnitSub cand A hA).property
          simpa [ballotSubmodule, hτ] using h⟩ : ballotSubmodule cand) =
        u W1 W2 (ballotUnitSub cand A hA) := by
    simpa [τ] using
      (lift_equivariance_apply (cand := cand) (u := u) (hequiv := hequiv)
        (W1 := W1) (W2 := W2) (σ := σ) (v := ballotUnitSub cand A hA))
  have hw :
      (⟨permuteVectorR τ ((ballotUnitSub cand A hA : ballotSubmodule cand) : VectorR C), by
        have h := IsBallotVector.permuteR (cand := cand) (τ := τ)
          (v := ((ballotUnitSub cand A hA : ballotSubmodule cand) : VectorR C))
          (ballotUnitSub cand A hA).property
        simpa [ballotSubmodule, hτ] using h⟩ : ballotSubmodule cand) =
        ballotUnitSub cand (permuteCommittee τ A) hAτ := by
    ext B
    simp [ballotUnitSub, permuteVectorR_ballotUnit, ballotUnit]
  simpa [hw] using hmain

lemma lift_equivariance_apply_ballotUnit_of_maps (cand : Finset C)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hequiv :
      ∀ W1 W2 : Finset C, ∀ σ : Equiv.Perm (CandSubtype cand),
        let τ := liftCandPerm cand σ
        u (permuteCommittee τ W1) (permuteCommittee τ W2) =
          permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ)) (u W1 W2))
    (W1 W2 A W1' W2' A' : Finset C)
    (σ : Equiv.Perm (CandSubtype cand))
    (hA : A ∈ ballotSpaceC cand)
    (hW1' : W1' = permuteCommittee (liftCandPerm cand σ) W1)
    (hW2' : W2' = permuteCommittee (liftCandPerm cand σ) W2)
    (hA' : A' = permuteCommittee (liftCandPerm cand σ) A) :
    u W1' W2'
      (ballotUnitSub cand A' (by
        simpa [hA'] using mem_ballotSpaceC_permuteCommittee_lift
          (cand := cand) (A := A) (σ := σ) hA))
      = u W1 W2 (ballotUnitSub cand A hA) := by
  subst W1' W2' A'
  simpa using
    lift_equivariance_apply_ballotUnit (cand := cand) (u := u) (hequiv := hequiv)
      (W1 := W1) (W2 := W2) (A := A) (σ := σ) hA

lemma antisym_apply_ballotUnit (cand : Finset C)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hsym : ∀ W1 W2 : Finset C, u W1 W2 = -u W2 W1)
    (W1 W2 A : Finset C) (hA : A ∈ ballotSpaceC cand) :
    u W1 W2 (ballotUnitSub cand A hA) =
      -u W2 W1 (ballotUnitSub cand A hA) := by
  simpa [hsym W1 W2] using
    congrArg (fun φ => φ (ballotUnitSub cand A hA)) (hsym W1 W2)

def S1Orbit (cand : Finset C)
    (W1 W2 A W1' W2' A' : Finset C) : Prop :=
  ∃ σ : Equiv.Perm (CandSubtype cand),
    W1' = permuteCommittee (liftCandPerm cand σ) W1 ∧
    W2' = permuteCommittee (liftCandPerm cand σ) W2 ∧
    A' = permuteCommittee (liftCandPerm cand σ) A

lemma S1Orbit.refl (cand W1 W2 A : Finset C) :
    S1Orbit cand W1 W2 A W1 W2 A := by
  refine ⟨1, ?_, ?_, ?_⟩ <;> simp [permuteCommittee, liftCandPerm_one]

lemma S1Orbit.symm (cand : Finset C)
    {W1 W2 A W1' W2' A' : Finset C}
    (h : S1Orbit cand W1 W2 A W1' W2' A') :
    S1Orbit cand W1' W2' A' W1 W2 A := by
  rcases h with ⟨σ, hW1, hW2, hA⟩
  refine ⟨σ.symm, ?_, ?_, ?_⟩
  · have h := congrArg (permuteCommittee (liftCandPerm cand σ).symm) hW1
    simpa [liftCandPerm_symm, permuteCommittee, Finset.image_image, Function.comp] using h.symm
  · have h := congrArg (permuteCommittee (liftCandPerm cand σ).symm) hW2
    simpa [liftCandPerm_symm, permuteCommittee, Finset.image_image, Function.comp] using h.symm
  · have h := congrArg (permuteCommittee (liftCandPerm cand σ).symm) hA
    simpa [liftCandPerm_symm, permuteCommittee, Finset.image_image, Function.comp] using h.symm

lemma S1Orbit.trans (cand : Finset C)
    {W1 W2 A W1' W2' A' W1'' W2'' A'' : Finset C}
    (h1 : S1Orbit cand W1 W2 A W1' W2' A')
    (h2 : S1Orbit cand W1' W2' A' W1'' W2'' A'') :
    S1Orbit cand W1 W2 A W1'' W2'' A'' := by
  rcases h1 with ⟨σ1, hW1, hW2, hA⟩
  rcases h2 with ⟨σ2, hW1', hW2', hA'⟩
  refine ⟨σ2 * σ1, ?_, ?_, ?_⟩
  · calc
      W1'' = permuteCommittee (liftCandPerm cand σ2) W1' := hW1'
      _ = permuteCommittee (liftCandPerm cand σ2)
            (permuteCommittee (liftCandPerm cand σ1) W1) := by simp [hW1]
      _ = permuteCommittee (liftCandPerm cand (σ2 * σ1)) W1 := by
            simp [permuteCommittee, Finset.image_image, liftCandPerm_mul]
  · calc
      W2'' = permuteCommittee (liftCandPerm cand σ2) W2' := hW2'
      _ = permuteCommittee (liftCandPerm cand σ2)
            (permuteCommittee (liftCandPerm cand σ1) W2) := by simp [hW2]
      _ = permuteCommittee (liftCandPerm cand (σ2 * σ1)) W2 := by
            simp [permuteCommittee, Finset.image_image, liftCandPerm_mul]
  · calc
      A'' = permuteCommittee (liftCandPerm cand σ2) A' := hA'
      _ = permuteCommittee (liftCandPerm cand σ2)
            (permuteCommittee (liftCandPerm cand σ1) A) := by simp [hA]
      _ = permuteCommittee (liftCandPerm cand (σ2 * σ1)) A := by
            simp [permuteCommittee, Finset.image_image, liftCandPerm_mul]

lemma S1Orbit.ballot_mem (cand : Finset C)
    {W1 W2 A W1' W2' A' : Finset C}
    (hA : A ∈ ballotSpaceC cand) (hOrb : S1Orbit cand W1 W2 A W1' W2' A') :
    A' ∈ ballotSpaceC cand := by
  rcases hOrb with ⟨σ, _hW1, _hW2, hA'⟩
  simpa [hA'] using mem_ballotSpaceC_permuteCommittee_lift
    (cand := cand) (A := A) (σ := σ) hA

lemma exists_perm_map_inside (B A1 A2 : Finset C) (hA1 : A1 ⊆ B)
    (hA2 : A2 ⊆ B) (hcard : A1.card = A2.card) :
    ∃ τ : Equiv.Perm C,
      permuteCommittee τ A1 = A2 ∧
      B.image τ = B ∧
      (∀ x, x ∉ B → τ x = x) := by
  classical
  let α := {x : C // x ∈ B}
  have hcard' :
      Fintype.card {x : α // (x : C) ∈ A1} =
        Fintype.card {x : α // (x : C) ∈ A2} := by
    calc
      Fintype.card {x : α // (x : C) ∈ A1} = A1.card := by
        simpa [α] using card_subtype_cand B A1 hA1
      _ = A2.card := hcard
      _ = Fintype.card {x : α // (x : C) ∈ A2} := by
        simpa [α] using (card_subtype_cand B A2 hA2).symm
  let e : {x : α // (x : C) ∈ A1} ≃ {x : α // (x : C) ∈ A2} :=
    Fintype.equivOfCardEq hcard'
  let σ : Equiv.Perm α := Equiv.extendSubtype e
  let τ : Equiv.Perm C := Equiv.Perm.ofSubtype (p := fun x : C => x ∈ B) σ
  have hsubset : A1.image τ ⊆ A2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyA1, rfl⟩
    have hyB : y ∈ B := hA1 hyA1
    have hy' : (⟨y, hyB⟩ : α).1 ∈ A1 := by
      simpa using hyA1
    have hmem : (σ ⟨y, hyB⟩).1 ∈ A2 := by
      have := Equiv.extendSubtype_mem (e := e) ⟨y, hyB⟩ hy'
      simpa [σ] using this
    have hτ : τ y = (σ ⟨y, hyB⟩).1 := by
      simpa [τ] using
        (Equiv.Perm.ofSubtype_apply_of_mem (p := fun x : C => x ∈ B) σ hyB)
    simpa [hτ] using hmem
  have hcardA2 : A2.card ≤ (A1.image τ).card := by
    have hcardImg : (A1.image τ).card = A1.card := by
      simpa using Finset.card_image_of_injective (s := A1) (f := τ) τ.injective
    simpa [hcard, hcardImg]
  have hA : A1.image τ = A2 := Finset.eq_of_subset_of_card_le hsubset hcardA2
  have hB : B.image τ = B := by
    have hsubsetB : B.image τ ⊆ B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hyB, rfl⟩
      have hy' :
          (fun x : C => x ∈ B) (τ y) ↔ (fun x : C => x ∈ B) y := by
        simpa [τ] using
          (Equiv.Perm.ofSubtype_apply_mem_iff_mem (p := fun x : C => x ∈ B) σ y)
      exact (hy'.2 hyB)
    have hcardB : B.card ≤ (B.image τ).card := by
      have hcardImg : (B.image τ).card = B.card := by
        simpa using Finset.card_image_of_injective (s := B) (f := τ) τ.injective
      simpa [hcardImg]
    exact Finset.eq_of_subset_of_card_le hsubsetB hcardB
  have hfix : ∀ x, x ∉ B → τ x = x := by
    intro x hx
    simpa [τ] using (Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y : C => y ∈ B) σ hx)
  exact ⟨τ, by simpa [permuteCommittee] using hA, hB, hfix⟩

lemma permuteCommittee_sdiff_eq_self_of_fix_outside
    (τ : Equiv.Perm C) (A B : Finset C)
    (hfix : ∀ x, x ∉ B → τ x = x) :
    permuteCommittee τ (A \ B) = A \ B := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyB : y ∉ B := (Finset.mem_sdiff.mp hy).2
    simpa [permuteCommittee, hfix y hyB] using hy
  · intro hx
    refine Finset.mem_image.mpr ?_
    refine ⟨x, hx, ?_⟩
    have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
    simpa [hfix x hxB]

lemma permuteCommittee_split_of_fix_outside
    (τ : Equiv.Perm C) (A B : Finset C)
    (hfix : ∀ x, x ∉ B → τ x = x) :
    permuteCommittee τ A = permuteCommittee τ (A ∩ B) ∪ (A \ B) := by
  have hsplit : (A ∩ B) ∪ (A \ B) = A := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxAB | hxAs
      · exact (Finset.mem_inter.mp hxAB).1
      · exact (Finset.mem_sdiff.mp hxAs).1
    · intro hxA
      by_cases hxB : x ∈ B
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxA, hxB⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩))
  calc
    permuteCommittee τ A = permuteCommittee τ ((A ∩ B) ∪ (A \ B)) := by
      simpa [hsplit]
    _ = permuteCommittee τ (A ∩ B) ∪ permuteCommittee τ (A \ B) := by
      simp [permuteCommittee, Finset.image_union]
    _ = permuteCommittee τ (A ∩ B) ∪ (A \ B) := by
      simp [permuteCommittee_sdiff_eq_self_of_fix_outside (τ := τ) (A := A) (B := B) hfix]

lemma permuteCommittee_eq_self_of_fix_outside_disjoint
    (τ : Equiv.Perm C) (W B : Finset C)
    (hfix : ∀ x, x ∉ B → τ x = x)
    (hdisj : Disjoint W B) :
    permuteCommittee τ W = W := by
  have hWB : ∀ x : C, x ∈ W → x ∉ B := by
    intro x hxW
    exact (Finset.disjoint_left.mp hdisj hxW)
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hyW, rfl⟩
    have hyB : y ∉ B := hWB y hyW
    simpa [hfix y hyB] using hyW
  · intro hx
    refine Finset.mem_image.mpr ?_
    refine ⟨x, hx, ?_⟩
    have hxB : x ∉ B := hWB x hx
    simpa [hfix x hxB]

lemma permuteCommittee_eq_self_of_fix_outside_subset
    (τ : Equiv.Perm C) (W B : Finset C)
    (hfix : ∀ x, x ∉ B → τ x = x)
    (hsub : B ⊆ W)
    (hB : permuteCommittee τ B = B) :
    permuteCommittee τ W = W := by
  have hWB : W ∩ B = B := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      exact (Finset.mem_inter.mp hx).2
    · intro hx
      exact Finset.mem_inter.mpr ⟨hsub hx, hx⟩
  calc
    permuteCommittee τ W = permuteCommittee τ (W ∩ B) ∪ (W \ B) :=
      permuteCommittee_split_of_fix_outside (τ := τ) (A := W) (B := B) hfix
    _ = B ∪ (W \ B) := by simp [hWB, hB]
    _ = W := by exact Finset.union_sdiff_of_subset hsub

lemma image_cand_of_fix_outside_subset
    (cand B : Finset C) (τ : Equiv.Perm C)
    (hsub : B ⊆ cand) (hB : B.image τ = B)
    (hfix : ∀ x, x ∉ B → τ x = x) :
    cand.image τ = cand := by
  have hsubset : cand.image τ ⊆ cand := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyCand, rfl⟩
    by_cases hyB : y ∈ B
    · have hτyB : τ y ∈ B.image τ := Finset.mem_image_of_mem τ hyB
      have hτyB' : τ y ∈ B := by simpa [hB] using hτyB
      exact hsub hτyB'
    · simpa [hfix y hyB] using hyCand
  have hcard : cand.card ≤ (cand.image τ).card := by
    have hcardEq : (cand.image τ).card = cand.card := by
      simpa using Finset.card_image_of_injective (s := cand) (f := τ) τ.injective
    simpa [hcardEq]
  exact Finset.eq_of_subset_of_card_le hsubset hcard

lemma exists_liftCandPerm_of_fix_outside (cand : Finset C) (τ : Equiv.Perm C)
    (hCand : cand.image τ = cand) (hfix : ∀ x, x ∉ cand → τ x = x) :
    ∃ σ : Equiv.Perm (CandSubtype cand), liftCandPerm cand σ = τ := by
  classical
  have hCandSymm : cand.image τ.symm = cand := by
    have h := congrArg (Finset.image τ.symm) hCand
    simpa [Finset.image_image, Function.comp] using h.symm
  have hg0 : ∀ x : C, (x ∈ cand) ↔ (τ x ∈ cand) := by
    intro x
    constructor
    · intro hx
      have hx' : τ x ∈ cand.image τ := Finset.mem_image_of_mem τ hx
      simpa [hCand] using hx'
    · intro hx
      have hx' : x ∈ cand.image τ.symm := by
        simpa using (Finset.mem_image_of_mem τ.symm hx)
      simpa [hCandSymm] using hx'
  have hg : ∀ x : C, (τ x ∈ cand) ↔ (x ∈ cand) := by
    intro x
    exact (hg0 x).symm
  refine ⟨τ.subtypePerm hg, ?_⟩
  ext x
  by_cases hx : x ∈ cand
  · simpa [liftCandPerm] using
      (Equiv.Perm.ofSubtype_subtypePerm_of_mem (p := fun y : C => y ∈ cand)
        (g := τ) (hg := hg) (a := x) hx)
  · have h1 : liftCandPerm cand (τ.subtypePerm hg) x = x := by
      simpa [liftCandPerm] using
        (Equiv.Perm.ofSubtype_subtypePerm_of_not_mem (p := fun y : C => y ∈ cand)
          (g := τ) (hg := hg) (a := x) hx)
    simp [h1, hfix x hx]

lemma S1Orbit_of_perm_fix_outside (cand : Finset C)
    (W1 W2 A W1' W2' A' : Finset C) (τ : Equiv.Perm C)
    (hCand : cand.image τ = cand) (hfix : ∀ x, x ∉ cand → τ x = x)
    (hW1 : W1' = permuteCommittee τ W1) (hW2 : W2' = permuteCommittee τ W2)
    (hA : A' = permuteCommittee τ A) :
    S1Orbit cand W1 W2 A W1' W2' A' := by
  rcases exists_liftCandPerm_of_fix_outside (cand := cand) (τ := τ) hCand hfix with ⟨σ, hσ⟩
  refine ⟨σ, ?_, ?_, ?_⟩ <;> simpa [hσ] using ‹_›

lemma S1Orbit_stabilizer_step_of_block (cand W1 W2 A A' B : Finset C)
    (hBsubCand : B ⊆ cand)
    (hW1 : B ⊆ W1 ∨ Disjoint W1 B)
    (hW2 : B ⊆ W2 ∨ Disjoint W2 B)
    (hcard : (A ∩ B).card = (A' ∩ B).card) :
    let A1 := (A' ∩ B) ∪ (A \ B)
    S1Orbit cand W1 W2 A W1 W2 A1 := by
  intro A1
  rcases exists_perm_map_inside (B := B) (A1 := A ∩ B) (A2 := A' ∩ B)
      (hA1 := by intro x hx; exact (Finset.mem_inter.mp hx).2)
      (hA2 := by intro x hx; exact (Finset.mem_inter.mp hx).2)
      hcard with ⟨τ, hmap, hBimg, hfixB⟩
  have hBperm : permuteCommittee τ B = B := by
    simpa [permuteCommittee] using hBimg
  have hW1perm : permuteCommittee τ W1 = W1 := by
    rcases hW1 with hW1sub | hW1disj
    · exact permuteCommittee_eq_self_of_fix_outside_subset
        (τ := τ) (W := W1) (B := B) (hfix := hfixB) hW1sub hBperm
    · exact permuteCommittee_eq_self_of_fix_outside_disjoint
        (τ := τ) (W := W1) (B := B) (hfix := hfixB) hW1disj
  have hW2perm : permuteCommittee τ W2 = W2 := by
    rcases hW2 with hW2sub | hW2disj
    · exact permuteCommittee_eq_self_of_fix_outside_subset
        (τ := τ) (W := W2) (B := B) (hfix := hfixB) hW2sub hBperm
    · exact permuteCommittee_eq_self_of_fix_outside_disjoint
        (τ := τ) (W := W2) (B := B) (hfix := hfixB) hW2disj
  have hAperm : permuteCommittee τ A = A1 := by
    calc
      permuteCommittee τ A = permuteCommittee τ (A ∩ B) ∪ (A \ B) :=
        permuteCommittee_split_of_fix_outside (τ := τ) (A := A) (B := B) hfixB
      _ = (A' ∩ B) ∪ (A \ B) := by simp [hmap]
      _ = A1 := rfl
  have hCand : cand.image τ = cand :=
    image_cand_of_fix_outside_subset (cand := cand) (B := B) (τ := τ) hBsubCand hBimg hfixB
  have hfixCand : ∀ x, x ∉ cand → τ x = x := by
    intro x hx
    exact hfixB x (fun hxB => hx (hBsubCand hxB))
  exact S1Orbit_of_perm_fix_outside (cand := cand)
    (W1 := W1) (W2 := W2) (A := A) (W1' := W1) (W2' := W2) (A' := A1)
    (τ := τ) hCand hfixCand (by simpa using hW1perm.symm) (by simpa using hW2perm.symm)
    (by simpa using hAperm.symm)

lemma S1Orbit_stabilizer_of_block_card_eq (cand : Finset C) (k : ℕ)
    {W1 W2 A A' : Finset C}
    (hW1 : W1 ∈ CommitteesC cand k) (hW2 : W2 ∈ CommitteesC cand k)
    (hA : A ∈ ballotSpaceC cand) (hA' : A' ∈ ballotSpaceC cand)
    (hI : (A ∩ (W1 ∩ W2)).card = (A' ∩ (W1 ∩ W2)).card)
    (hX : (A ∩ (W1 \ W2)).card = (A' ∩ (W1 \ W2)).card)
    (hY : (A ∩ (W2 \ W1)).card = (A' ∩ (W2 \ W1)).card)
    (hO : (A ∩ (cand \ (W1 ∪ W2))).card = (A' ∩ (cand \ (W1 ∪ W2))).card) :
    S1Orbit cand W1 W2 A W1 W2 A' := by
  let I := W1 ∩ W2
  let X := W1 \ W2
  let Y := W2 \ W1
  let O := cand \ (W1 ∪ W2)
  have hW1sub : W1 ⊆ cand := (mem_CommitteesC_iff (cand := cand) (W := W1) (k := k)).1 hW1 |>.1
  have hW2sub : W2 ⊆ cand := (mem_CommitteesC_iff (cand := cand) (W := W2) (k := k)).1 hW2 |>.1
  have hIsubCand : I ⊆ cand := by
    intro x hx
    exact hW1sub (by simpa [I] using (Finset.mem_inter.mp hx).1)
  have hXsubCand : X ⊆ cand := by
    intro x hx
    exact hW1sub (by simpa [X] using (Finset.mem_sdiff.mp hx).1)
  have hYsubCand : Y ⊆ cand := by
    intro x hx
    exact hW2sub (by simpa [Y] using (Finset.mem_sdiff.mp hx).1)
  have hOsubCand : O ⊆ cand := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have hI' : (A ∩ I).card = (A' ∩ I).card := by simpa [I] using hI
  have hX' : (A ∩ X).card = (A' ∩ X).card := by simpa [X] using hX
  have hY' : (A ∩ Y).card = (A' ∩ Y).card := by simpa [Y] using hY
  have hO' : (A ∩ O).card = (A' ∩ O).card := by simpa [O] using hO
  have hI_sub_W1 : I ⊆ W1 := by
    simpa [I] using (Finset.inter_subset_left : W1 ∩ W2 ⊆ W1)
  have hI_sub_W2 : I ⊆ W2 := by
    simpa [I] using (Finset.inter_subset_right : W1 ∩ W2 ⊆ W2)
  have hX_sub_W1 : X ⊆ W1 := by
    simpa [X] using (Finset.sdiff_subset : W1 \ W2 ⊆ W1)
  have hY_sub_W2 : Y ⊆ W2 := by
    simpa [Y] using (Finset.sdiff_subset : W2 \ W1 ⊆ W2)
  have hW2_disj_X : Disjoint W2 X := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxW2 hxX
    exact (Finset.mem_sdiff.mp (by simpa [X] using hxX)).2 hxW2
  have hW1_disj_Y : Disjoint W1 Y := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxW1 hxY
    exact (Finset.mem_sdiff.mp (by simpa [Y] using hxY)).2 hxW1
  have hW1_disj_O : Disjoint W1 O := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxW1 hxO
    exact (Finset.mem_sdiff.mp (by simpa [O] using hxO)).2 (Finset.mem_union.mpr (Or.inl hxW1))
  have hW2_disj_O : Disjoint W2 O := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxW2 hxO
    exact (Finset.mem_sdiff.mp (by simpa [O] using hxO)).2 (Finset.mem_union.mpr (Or.inr hxW2))
  let A1 : Finset C := (A' ∩ I) ∪ (A \ I)
  have hOrb1 : S1Orbit cand W1 W2 A W1 W2 A1 := by
    exact S1Orbit_stabilizer_step_of_block (cand := cand) (W1 := W1) (W2 := W2)
      (A := A) (A' := A') (B := I) hIsubCand
      (Or.inl hI_sub_W1) (Or.inl hI_sub_W2) hI'
  have hIX : Disjoint I X := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxI hxX
    have hxI' : x ∈ W1 ∩ W2 := by simpa [I] using hxI
    have hxX' : x ∈ W1 \ W2 := by simpa [X] using hxX
    exact (Finset.mem_sdiff.mp hxX').2 (Finset.mem_inter.mp hxI').2
  have hA1X : (A1 ∩ X).card = (A' ∩ X).card := by
    have hA1Xeq : A1 ∩ X = A ∩ X := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxA1, hxX⟩
        rcases Finset.mem_union.mp hxA1 with hxA'I | hxAsd
        · have hxI : x ∈ I := (Finset.mem_inter.mp hxA'I).2
          exact (False.elim ((Finset.disjoint_left.mp hIX) hxI hxX))
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxAsd).1, hxX⟩
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxX⟩
        have hxNotI : x ∉ I := by
          intro hxI
          exact (Finset.disjoint_left.mp hIX) hxI hxX
        exact Finset.mem_inter.mpr ⟨
          Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxA, hxNotI⟩)),
          hxX⟩
    calc
      (A1 ∩ X).card = (A ∩ X).card := by simpa [hA1Xeq]
      _ = (A' ∩ X).card := hX'
  let A2 : Finset C := (A' ∩ X) ∪ (A1 \ X)
  have hOrb2 : S1Orbit cand W1 W2 A1 W1 W2 A2 := by
    exact S1Orbit_stabilizer_step_of_block (cand := cand) (W1 := W1) (W2 := W2)
      (A := A1) (A' := A') (B := X) hXsubCand
      (Or.inl hX_sub_W1) (Or.inr hW2_disj_X) hA1X
  have hIY : Disjoint I Y := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxI hxY
    have hxI' : x ∈ W1 ∩ W2 := by simpa [I] using hxI
    have hxY' : x ∈ W2 \ W1 := by simpa [Y] using hxY
    exact (Finset.mem_sdiff.mp hxY').2 (Finset.mem_inter.mp hxI').1
  have hXY : Disjoint X Y := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxX hxY
    have hxX' : x ∈ W1 \ W2 := by simpa [X] using hxX
    have hxY' : x ∈ W2 \ W1 := by simpa [Y] using hxY
    exact (Finset.mem_sdiff.mp hxX').2 (Finset.mem_sdiff.mp hxY').1
  have hA2Y : (A2 ∩ Y).card = (A' ∩ Y).card := by
    have hA2Yeq : A2 ∩ Y = A ∩ Y := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxA2, hxY⟩
        rcases Finset.mem_union.mp hxA2 with hxA'X | hxA1sX
        · have hxX : x ∈ X := (Finset.mem_inter.mp hxA'X).2
          exact (False.elim ((Finset.disjoint_left.mp hXY) hxX hxY))
        · have hxA1 : x ∈ A1 := (Finset.mem_sdiff.mp hxA1sX).1
          rcases Finset.mem_union.mp hxA1 with hxA'I | hxAsI
          · have hxI : x ∈ I := (Finset.mem_inter.mp hxA'I).2
            exact (False.elim ((Finset.disjoint_left.mp hIY) hxI hxY))
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxAsI).1, hxY⟩
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxY⟩
        have hxNotI : x ∉ I := by
          intro hxI
          exact (Finset.disjoint_left.mp hIY) hxI hxY
        have hxNotX : x ∉ X := by
          intro hxX
          exact (Finset.disjoint_left.mp hXY) hxX hxY
        have hxA1 : x ∈ A1 := by
          refine Finset.mem_union.mpr (Or.inr ?_)
          exact Finset.mem_sdiff.mpr ⟨hxA, hxNotI⟩
        have hxA2 : x ∈ A2 := by
          refine Finset.mem_union.mpr (Or.inr ?_)
          exact Finset.mem_sdiff.mpr ⟨hxA1, hxNotX⟩
        exact Finset.mem_inter.mpr ⟨hxA2, hxY⟩
    calc
      (A2 ∩ Y).card = (A ∩ Y).card := by simpa [hA2Yeq]
      _ = (A' ∩ Y).card := hY'
  let A3 : Finset C := (A' ∩ Y) ∪ (A2 \ Y)
  have hOrb3 : S1Orbit cand W1 W2 A2 W1 W2 A3 := by
    exact S1Orbit_stabilizer_step_of_block (cand := cand) (W1 := W1) (W2 := W2)
      (A := A2) (A' := A') (B := Y) hYsubCand
      (Or.inr hW1_disj_Y) (Or.inl hY_sub_W2) hA2Y
  have hIO : Disjoint I O := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxI hxO
    have hxI' : x ∈ W1 ∩ W2 := by simpa [I] using hxI
    exact (Finset.mem_sdiff.mp (by simpa [O] using hxO)).2
      (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hxI').1))
  have hXO : Disjoint X O := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxX hxO
    have hxX' : x ∈ W1 \ W2 := by simpa [X] using hxX
    exact (Finset.mem_sdiff.mp (by simpa [O] using hxO)).2
      (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hxX').1))
  have hYO : Disjoint Y O := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxY hxO
    have hxY' : x ∈ W2 \ W1 := by simpa [Y] using hxY
    exact (Finset.mem_sdiff.mp (by simpa [O] using hxO)).2
      (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hxY').1))
  have hA3O : (A3 ∩ O).card = (A' ∩ O).card := by
    have hA3Oeq : A3 ∩ O = A ∩ O := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxA3, hxO⟩
        rcases Finset.mem_union.mp hxA3 with hxA'Y | hxA2sY
        · have hxY : x ∈ Y := (Finset.mem_inter.mp hxA'Y).2
          exact (False.elim ((Finset.disjoint_left.mp hYO) hxY hxO))
        · have hxA2 : x ∈ A2 := (Finset.mem_sdiff.mp hxA2sY).1
          rcases Finset.mem_union.mp hxA2 with hxA'X | hxA1sX
          · have hxX : x ∈ X := (Finset.mem_inter.mp hxA'X).2
            exact (False.elim ((Finset.disjoint_left.mp hXO) hxX hxO))
          · have hxA1 : x ∈ A1 := (Finset.mem_sdiff.mp hxA1sX).1
            rcases Finset.mem_union.mp hxA1 with hxA'I | hxAsI
            · have hxI : x ∈ I := (Finset.mem_inter.mp hxA'I).2
              exact (False.elim ((Finset.disjoint_left.mp hIO) hxI hxO))
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxAsI).1, hxO⟩
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxO⟩
        have hxNotI : x ∉ I := by
          intro hxI
          exact (Finset.disjoint_left.mp hIO) hxI hxO
        have hxNotX : x ∉ X := by
          intro hxX
          exact (Finset.disjoint_left.mp hXO) hxX hxO
        have hxNotY : x ∉ Y := by
          intro hxY
          exact (Finset.disjoint_left.mp hYO) hxY hxO
        have hxA1 : x ∈ A1 := by
          refine Finset.mem_union.mpr (Or.inr ?_)
          exact Finset.mem_sdiff.mpr ⟨hxA, hxNotI⟩
        have hxA2 : x ∈ A2 := by
          refine Finset.mem_union.mpr (Or.inr ?_)
          exact Finset.mem_sdiff.mpr ⟨hxA1, hxNotX⟩
        have hxA3 : x ∈ A3 := by
          refine Finset.mem_union.mpr (Or.inr ?_)
          exact Finset.mem_sdiff.mpr ⟨hxA2, hxNotY⟩
        exact Finset.mem_inter.mpr ⟨hxA3, hxO⟩
    calc
      (A3 ∩ O).card = (A ∩ O).card := by simpa [hA3Oeq]
      _ = (A' ∩ O).card := hO'
  let A4 : Finset C := (A' ∩ O) ∪ (A3 \ O)
  have hOrb4 : S1Orbit cand W1 W2 A3 W1 W2 A4 := by
    exact S1Orbit_stabilizer_step_of_block (cand := cand) (W1 := W1) (W2 := W2)
      (A := A3) (A' := A') (B := O) hOsubCand
      (Or.inr hW1_disj_O) (Or.inr hW2_disj_O) hA3O
  have hAsubCand : A ⊆ cand := (mem_ballotSpaceC_iff (cand := cand) (A := A)).1 hA |>.1
  have hA'subCand : A' ⊆ cand := (mem_ballotSpaceC_iff (cand := cand) (A := A')).1 hA' |>.1
  have hA4eq : A4 = A' := by
    ext x
    by_cases hxCand : x ∈ cand
    · by_cases hxW1 : x ∈ W1
      · by_cases hxW2 : x ∈ W2
        · have hxI : x ∈ I := by simpa [I] using Finset.mem_inter.mpr ⟨hxW1, hxW2⟩
          simp [A4, A3, A2, A1, I, X, Y, O, hxCand, hxW1, hxW2, hxI]
        · have hxX : x ∈ X := by simpa [X] using Finset.mem_sdiff.mpr ⟨hxW1, hxW2⟩
          simp [A4, A3, A2, A1, I, X, Y, O, hxCand, hxW1, hxW2, hxX]
      · by_cases hxW2 : x ∈ W2
        · have hxY : x ∈ Y := by simpa [Y] using Finset.mem_sdiff.mpr ⟨hxW2, hxW1⟩
          simp [A4, A3, A2, A1, I, X, Y, O, hxCand, hxW1, hxW2, hxY]
        · have hxO : x ∈ O := by
            simp [O, hxCand, hxW1, hxW2]
          simp [A4, A3, A2, A1, I, X, Y, O, hxW1, hxW2, hxO]
    · have hxA : x ∉ A := fun hx => hxCand (hAsubCand hx)
      have hxA' : x ∉ A' := fun hx => hxCand (hA'subCand hx)
      simp [A4, A3, A2, A1, I, X, Y, O, hxCand, hxA, hxA']
  have hOrb123 : S1Orbit cand W1 W2 A W1 W2 A3 :=
    S1Orbit.trans (cand := cand) hOrb1 (S1Orbit.trans (cand := cand) hOrb2 hOrb3)
  have hOrb1234 : S1Orbit cand W1 W2 A W1 W2 A4 :=
    S1Orbit.trans (cand := cand) hOrb123 hOrb4
  simpa [hA4eq] using hOrb1234

lemma card_inter_W1_decomp (A W1 W2 : Finset C) :
    (A ∩ W1).card = (A ∩ (W1 ∩ W2)).card + (A ∩ (W1 \ W2)).card := by
  have hdecomp : A ∩ W1 = (A ∩ (W1 ∩ W2)) ∪ (A ∩ (W1 \ W2)) := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxW1⟩
      by_cases hxW2 : x ∈ W2
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxA, Finset.mem_inter.mpr ⟨hxW1, hxW2⟩⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨hxW1, hxW2⟩⟩))
    · intro hx
      rcases Finset.mem_union.mp hx with hxI | hxX
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxI).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hxI).2).1⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxX).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxX).2).1⟩
  have hdisj : Disjoint (A ∩ (W1 ∩ W2)) (A ∩ (W1 \ W2)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (by simpa using (Finset.mem_inter.mp hx2).2)).2
      ((Finset.mem_inter.mp (by simpa using (Finset.mem_inter.mp hx1).2)).2)
  calc
    (A ∩ W1).card = ((A ∩ (W1 ∩ W2)) ∪ (A ∩ (W1 \ W2))).card := by simpa [hdecomp]
    _ = (A ∩ (W1 ∩ W2)).card + (A ∩ (W1 \ W2)).card := by
      have hcard := Finset.card_union_add_card_inter (A ∩ (W1 ∩ W2)) (A ∩ (W1 \ W2))
      simpa [hdisj, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcard

lemma card_inter_W2_decomp (A W1 W2 : Finset C) :
    (A ∩ W2).card = (A ∩ (W1 ∩ W2)).card + (A ∩ (W2 \ W1)).card := by
  have hdecomp : A ∩ W2 = (A ∩ (W1 ∩ W2)) ∪ (A ∩ (W2 \ W1)) := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxW2⟩
      by_cases hxW1 : x ∈ W1
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxA, Finset.mem_inter.mpr ⟨hxW1, hxW2⟩⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨hxW2, hxW1⟩⟩))
    · intro hx
      rcases Finset.mem_union.mp hx with hxI | hxY
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxI).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hxI).2).2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxY).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxY).2).1⟩
  have hdisj : Disjoint (A ∩ (W1 ∩ W2)) (A ∩ (W2 \ W1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (by simpa using (Finset.mem_inter.mp hx2).2)).2
      ((Finset.mem_inter.mp (by simpa using (Finset.mem_inter.mp hx1).2)).1)
  calc
    (A ∩ W2).card = ((A ∩ (W1 ∩ W2)) ∪ (A ∩ (W2 \ W1))).card := by simpa [hdecomp]
    _ = (A ∩ (W1 ∩ W2)).card + (A ∩ (W2 \ W1)).card := by
      have hcard := Finset.card_union_add_card_inter (A ∩ (W1 ∩ W2)) (A ∩ (W2 \ W1))
      simpa [hdisj, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcard

lemma inter_outside_eq_sdiff (A cand W1 W2 : Finset C) (hA : A ⊆ cand) :
    A ∩ (cand \ (W1 ∪ W2)) = A \ (W1 ∪ W2) := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hxA, hxOut⟩
    exact Finset.mem_sdiff.mpr ⟨hxA, (Finset.mem_sdiff.mp hxOut).2⟩
  · intro hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxNot⟩
    exact Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨hA hxA, hxNot⟩⟩

lemma card_inter_union_add_card_inter (A W1 W2 : Finset C) :
    (A ∩ (W1 ∪ W2)).card + (A ∩ (W1 ∩ W2)).card =
      (A ∩ W1).card + (A ∩ W2).card := by
  have hU : A ∩ (W1 ∪ W2) = (A ∩ W1) ∪ (A ∩ W2) := by
    ext x
    simp [and_or_left]
  have hI : A ∩ (W1 ∩ W2) = (A ∩ W1) ∩ (A ∩ W2) := by
    ext x
    simp [and_left_comm]
  calc
    (A ∩ (W1 ∪ W2)).card + (A ∩ (W1 ∩ W2)).card =
        ((A ∩ W1) ∪ (A ∩ W2)).card + ((A ∩ W1) ∩ (A ∩ W2)).card := by
          simpa [hU, hI]
    _ = (A ∩ W1).card + (A ∩ W2).card := by
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
            Finset.card_union_add_card_inter (A ∩ W1) (A ∩ W2)

lemma card_inter_outside_formula (A cand W1 W2 : Finset C) (hA : A ⊆ cand) :
    (A ∩ (cand \ (W1 ∪ W2))).card = A.card - (A ∩ (W1 ∪ W2)).card := by
  have hEq : A ∩ (cand \ (W1 ∪ W2)) = A \ (W1 ∪ W2) :=
    inter_outside_eq_sdiff (A := A) (cand := cand) (W1 := W1) (W2 := W2) hA
  have hcard := Finset.card_sdiff_add_card_inter A (W1 ∪ W2)
  have hcard' :
      (A ∩ (cand \ (W1 ∪ W2))).card + (A ∩ (W1 ∪ W2)).card = A.card := by
    simpa [hEq, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcard
  omega

lemma card_inter_le_one_of_card_one (A X : Finset C) (hX : X.card = 1) :
    (A ∩ X).card ≤ 1 := by
  have hsub : A ∩ X ⊆ X := by intro x hx; exact (Finset.mem_inter.mp hx).2
  exact Nat.le_trans (Finset.card_le_card hsub) (by simpa [hX])

lemma mem_iff_of_inter_singleton_card_eq (A : Finset C) (a : C) :
    (A ∩ ({a} : Finset C)).card = 1 ↔ a ∈ A := by
  constructor
  · intro h
    have hpos : 0 < (A ∩ ({a} : Finset C)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
    have hxa : x = a := by
      exact Finset.mem_singleton.mp ((Finset.mem_inter.mp hx).2)
    simpa [hxa] using (Finset.mem_inter.mp hx).1
  · intro ha
    have hmem : a ∈ A ∩ ({a} : Finset C) := Finset.mem_inter.mpr ⟨ha, by simp⟩
    have hsub : A ∩ ({a} : Finset C) ⊆ ({a} : Finset C) := by
      intro x hx
      exact (Finset.mem_inter.mp hx).2
    have hle : (A ∩ ({a} : Finset C)).card ≤ 1 := by
      exact Nat.le_trans (Finset.card_le_card hsub) (by simp)
    have hpos : 0 < (A ∩ ({a} : Finset C)).card := Finset.card_pos.mpr ⟨a, hmem⟩
    omega

lemma S1Orbit_swap_of_card_one_eqCounts
    (cand : Finset C) (k : ℕ)
    {W1 W2 A : Finset C}
    (hW1 : W1 ∈ CommitteesC cand k) (hW2 : W2 ∈ CommitteesC cand k)
    (hA : A ∈ ballotSpaceC cand)
    (hDiff : (W1 \ W2).card = 1)
    (hEq : (A ∩ W1).card = (A ∩ W2).card) :
    S1Orbit cand W1 W2 A W2 W1 A := by
  classical
  have _hA : A ∈ ballotSpaceC cand := hA
  have hDiff' : (W2 \ W1).card = 1 := by
    have hsdiff := card_sdiff_eq_of_mem_CommitteesC (cand := cand) (k := k)
      (hW1 := hW1) (hW2 := hW2)
    omega
  rcases Finset.card_eq_one.mp hDiff with ⟨a, ha⟩
  rcases Finset.card_eq_one.mp hDiff' with ⟨b, hb⟩
  have hW1sub : W1 ⊆ cand := (mem_CommitteesC_iff (cand := cand) (W := W1) (k := k)).1 hW1 |>.1
  have hW2sub : W2 ⊆ cand := (mem_CommitteesC_iff (cand := cand) (W := W2) (k := k)).1 hW2 |>.1
  have haW1 : a ∈ W1 := by
    have : a ∈ W1 \ W2 := by simpa [ha]
    exact (Finset.mem_sdiff.mp this).1
  have haNotW2 : a ∉ W2 := by
    have : a ∈ W1 \ W2 := by simpa [ha]
    exact (Finset.mem_sdiff.mp this).2
  have hbW2 : b ∈ W2 := by
    have : b ∈ W2 \ W1 := by simpa [hb]
    exact (Finset.mem_sdiff.mp this).1
  have hbNotW1 : b ∉ W1 := by
    have : b ∈ W2 \ W1 := by simpa [hb]
    exact (Finset.mem_sdiff.mp this).2
  have hcardAB : (A ∩ ({a} : Finset C)).card = (A ∩ ({b} : Finset C)).card := by
    have hW1decomp := card_inter_W1_decomp (A := A) (W1 := W1) (W2 := W2)
    have hW2decomp := card_inter_W2_decomp (A := A) (W1 := W1) (W2 := W2)
    have hxy : (A ∩ (W1 \ W2)).card = (A ∩ (W2 \ W1)).card := by
      omega
    simpa [ha, hb] using hxy
  have hABiff : a ∈ A ↔ b ∈ A := by
    constructor
    · intro haA
      have hca : (A ∩ ({a} : Finset C)).card = 1 :=
        (mem_iff_of_inter_singleton_card_eq (A := A) (a := a)).2 haA
      have hcb : (A ∩ ({b} : Finset C)).card = 1 := by simpa [hcardAB] using hca
      exact (mem_iff_of_inter_singleton_card_eq (A := A) (a := b)).1 hcb
    · intro hbA
      have hcb : (A ∩ ({b} : Finset C)).card = 1 :=
        (mem_iff_of_inter_singleton_card_eq (A := A) (a := b)).2 hbA
      have hca : (A ∩ ({a} : Finset C)).card = 1 := by simpa [hcardAB] using hcb
      exact (mem_iff_of_inter_singleton_card_eq (A := A) (a := a)).1 hca
  have hW1W2_iff : ∀ {x : C}, x ≠ a → x ≠ b → (x ∈ W1 ↔ x ∈ W2) := by
    intro x hxa hxb
    constructor
    · intro hxW1
      by_cases hxW2 : x ∈ W2
      · exact hxW2
      · have hxDiff : x ∈ W1 \ W2 := Finset.mem_sdiff.mpr ⟨hxW1, hxW2⟩
        have hxa' : x = a := Finset.mem_singleton.mp (by simpa [ha] using hxDiff)
        exact False.elim (hxa hxa')
    · intro hxW2
      by_cases hxW1 : x ∈ W1
      · exact hxW1
      · have hxDiff : x ∈ W2 \ W1 := Finset.mem_sdiff.mpr ⟨hxW2, hxW1⟩
        have hxb' : x = b := Finset.mem_singleton.mp (by simpa [hb] using hxDiff)
        exact False.elim (hxb hxb')
  let τ : Equiv.Perm C := Equiv.swap a b
  have hW1perm : permuteCommittee τ W1 = W2 := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨y, hyW1, rfl⟩
      by_cases hya : y = a
      · subst hya
        simpa [τ]
      · by_cases hyb : y = b
        · subst hyb
          exact False.elim (hbNotW1 hyW1)
        · have hyW2 : y ∈ W2 := (hW1W2_iff (x := y) hya hyb).1 hyW1
          simpa [τ, Equiv.swap_apply_def, hya, hyb] using hyW2
    · intro hxW2
      by_cases hxa : x = a
      · subst hxa
        exact False.elim (haNotW2 hxW2)
      · by_cases hxb : x = b
        · subst hxb
          refine Finset.mem_image.mpr ⟨a, haW1, ?_⟩
          simp [τ]
        · have hxW1 : x ∈ W1 := (hW1W2_iff (x := x) hxa hxb).2 hxW2
          refine Finset.mem_image.mpr ⟨x, hxW1, ?_⟩
          simp [τ, Equiv.swap_apply_def, hxa, hxb]
  have hW2perm : permuteCommittee τ W2 = W1 := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨y, hyW2, rfl⟩
      by_cases hya : y = a
      · subst hya
        exact False.elim (haNotW2 hyW2)
      · by_cases hyb : y = b
        · subst hyb
          simpa [τ] using haW1
        · have hyW1 : y ∈ W1 := (hW1W2_iff (x := y) hya hyb).2 hyW2
          simpa [τ, Equiv.swap_apply_def, hya, hyb] using hyW1
    · intro hxW1
      by_cases hxa : x = a
      · subst hxa
        refine Finset.mem_image.mpr ⟨b, hbW2, ?_⟩
        simp [τ]
      · by_cases hxb : x = b
        · subst hxb
          exact False.elim (hbNotW1 hxW1)
        · have hxW2 : x ∈ W2 := (hW1W2_iff (x := x) hxa hxb).1 hxW1
          refine Finset.mem_image.mpr ⟨x, hxW2, ?_⟩
          simp [τ, Equiv.swap_apply_def, hxa, hxb]
  have hAperm : permuteCommittee τ A = A := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨y, hyA, rfl⟩
      by_cases hya : y = a
      · subst hya
        simpa [τ] using (hABiff.mp hyA)
      · by_cases hyb : y = b
        · subst hyb
          simpa [τ] using (hABiff.mpr hyA)
        · simpa [τ, Equiv.swap_apply_def, hya, hyb] using hyA
    · intro hxA
      by_cases hxa : x = a
      · subst hxa
        refine Finset.mem_image.mpr ⟨b, hABiff.mp hxA, ?_⟩
        simp [τ]
      · by_cases hxb : x = b
        · subst hxb
          refine Finset.mem_image.mpr ⟨a, hABiff.mpr hxA, ?_⟩
          simp [τ]
        · refine Finset.mem_image.mpr ⟨x, hxA, ?_⟩
          simp [τ, Equiv.swap_apply_def, hxa, hxb]
  have hPairSub : ({a, b} : Finset C) ⊆ cand := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact hW1sub haW1
    · have : x = b := Finset.mem_singleton.mp hxb
      subst this
      exact hW2sub hbW2
  have hPairImg : ({a, b} : Finset C).image τ = ({a, b} : Finset C) := by
    ext x
    by_cases hxa : x = a
    · subst hxa
      simp [τ]
    · by_cases hxb : x = b
      · subst hxb
        simp [τ]
      · simp [τ, hxa, hxb]
  have hfixPair : ∀ x, x ∉ ({a, b} : Finset C) → τ x = x := by
    intro x hx
    have hxa : x ≠ a := by
      intro h
      apply hx
      simp [h]
    have hxb : x ≠ b := by
      intro h
      apply hx
      simp [h]
    simp [τ, Equiv.swap_apply_def, hxa, hxb]
  have hCand : cand.image τ = cand :=
    image_cand_of_fix_outside_subset (cand := cand) (B := ({a, b} : Finset C)) (τ := τ)
      hPairSub hPairImg hfixPair
  have hfixCand : ∀ x, x ∉ cand → τ x = x := by
    intro x hx
    exact hfixPair x (fun hxPair => hx (hPairSub hxPair))
  exact S1Orbit_of_perm_fix_outside (cand := cand)
    (W1 := W1) (W2 := W2) (A := A) (W1' := W2) (W2' := W1) (A' := A)
    (τ := τ) hCand hfixCand (by simpa using hW1perm.symm) (by simpa using hW2perm.symm)
    (by simpa using hAperm.symm)

lemma block_counts_offdiag
    (cand : Finset C) (k : ℕ)
    {W1 W2 A A' : Finset C}
    (hW1 : W1 ∈ CommitteesC cand k) (hW2 : W2 ∈ CommitteesC cand k)
    (hA : A ∈ ballotSpaceC cand) (hA' : A' ∈ ballotSpaceC cand)
    (hDiff : (W1 \ W2).card = 1)
    (hCard : A.card = A'.card)
    (h1 : (A ∩ W1).card = (A' ∩ W1).card)
    (h2 : (A ∩ W2).card = (A' ∩ W2).card)
    (hNe : (A ∩ W1).card ≠ (A ∩ W2).card) :
    (A ∩ (W1 ∩ W2)).card = (A' ∩ (W1 ∩ W2)).card ∧
    (A ∩ (W1 \ W2)).card = (A' ∩ (W1 \ W2)).card ∧
    (A ∩ (W2 \ W1)).card = (A' ∩ (W2 \ W1)).card ∧
    (A ∩ (cand \ (W1 ∪ W2))).card = (A' ∩ (cand \ (W1 ∪ W2))).card := by
  have hA_sub : A ⊆ cand := (mem_ballotSpaceC_iff (cand := cand) (A := A)).1 hA |>.1
  have hA'_sub : A' ⊆ cand := (mem_ballotSpaceC_iff (cand := cand) (A := A')).1 hA' |>.1
  have hDiff' : (W2 \ W1).card = 1 := by
    have h := card_sdiff_eq_of_mem_CommitteesC (cand := cand) (k := k) (hW1 := hW1) (hW2 := hW2)
    omega
  have hx_le : (A ∩ (W1 \ W2)).card ≤ 1 :=
    card_inter_le_one_of_card_one (A := A) (X := W1 \ W2) hDiff
  have hy_le : (A ∩ (W2 \ W1)).card ≤ 1 :=
    card_inter_le_one_of_card_one (A := A) (X := W2 \ W1) hDiff'
  have hx'_le : (A' ∩ (W1 \ W2)).card ≤ 1 :=
    card_inter_le_one_of_card_one (A := A') (X := W1 \ W2) hDiff
  have hy'_le : (A' ∩ (W2 \ W1)).card ≤ 1 :=
    card_inter_le_one_of_card_one (A := A') (X := W2 \ W1) hDiff'
  have hW1A := card_inter_W1_decomp (A := A) (W1 := W1) (W2 := W2)
  have hW2A := card_inter_W2_decomp (A := A) (W1 := W1) (W2 := W2)
  have hW1A' := card_inter_W1_decomp (A := A') (W1 := W1) (W2 := W2)
  have hW2A' := card_inter_W2_decomp (A := A') (W1 := W1) (W2 := W2)
  have hNe' : (A' ∩ W1).card ≠ (A' ∩ W2).card := by
    simpa [h1, h2] using hNe
  have hIeq : (A ∩ (W1 ∩ W2)).card = (A' ∩ (W1 ∩ W2)).card := by
    omega
  have hXeq : (A ∩ (W1 \ W2)).card = (A' ∩ (W1 \ W2)).card := by
    omega
  have hYeq : (A ∩ (W2 \ W1)).card = (A' ∩ (W2 \ W1)).card := by
    omega
  have hU : (A ∩ (W1 ∪ W2)).card = (A' ∩ (W1 ∪ W2)).card := by
    have hUA := card_inter_union_add_card_inter (A := A) (W1 := W1) (W2 := W2)
    have hUA' := card_inter_union_add_card_inter (A := A') (W1 := W1) (W2 := W2)
    omega
  have hOeq : (A ∩ (cand \ (W1 ∪ W2))).card = (A' ∩ (cand \ (W1 ∪ W2))).card := by
    have hOA := card_inter_outside_formula (A := A) (cand := cand) (W1 := W1) (W2 := W2) hA_sub
    have hOA' := card_inter_outside_formula (A := A') (cand := cand) (W1 := W1) (W2 := W2) hA'_sub
    omega
  exact ⟨hIeq, hXeq, hYeq, hOeq⟩

/-
`s1` combinatorics stage:
- Off-diagonal count reduction (`block_counts_offdiag`) + orbit invariance.
- Diagonal case: build an explicit swap orbit fixing the ballot and derive zero via antisymmetry.
-/

lemma offdiag_count_invariance_of_orbit_invariance
    (cand : Finset C) (k : ℕ)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hInv :
      ∀ W1 W2 A W1' W2' A' : Finset C,
        ∀ hA : A ∈ ballotSpaceC cand,
        ∀ hOrb : S1Orbit cand W1 W2 A W1' W2' A',
          u W1' W2' (ballotUnitSub cand A' (S1Orbit.ballot_mem (cand := cand) hA hOrb)) =
            u W1 W2 (ballotUnitSub cand A hA))
    {W1 W2 A A' : Finset C}
    (hW1 : W1 ∈ CommitteesC cand k) (hW2 : W2 ∈ CommitteesC cand k)
    (hA : A ∈ ballotSpaceC cand) (hA' : A' ∈ ballotSpaceC cand)
    (hDiff : (W1 \ W2).card = 1)
    (hCard : A.card = A'.card)
    (h1 : (A ∩ W1).card = (A' ∩ W1).card)
    (h2 : (A ∩ W2).card = (A' ∩ W2).card)
    (hNe : (A ∩ W1).card ≠ (A ∩ W2).card) :
    u W1 W2 (ballotUnitSub cand A' hA') =
      u W1 W2 (ballotUnitSub cand A hA) := by
  rcases block_counts_offdiag (cand := cand) (k := k) (hW1 := hW1) (hW2 := hW2) (hA := hA)
      (hA' := hA') (hDiff := hDiff) (hCard := hCard) (h1 := h1) (h2 := h2) (hNe := hNe) with
    ⟨hI, hX, hY, hO⟩
  have hOrb : S1Orbit cand W1 W2 A W1 W2 A' :=
    S1Orbit_stabilizer_of_block_card_eq (cand := cand) (k := k)
      (hW1 := hW1) (hW2 := hW2) (hA := hA) (hA' := hA')
      (hI := hI) (hX := hX) (hY := hY) (hO := hO)
  have hA'orb : A' ∈ ballotSpaceC cand := S1Orbit.ballot_mem (cand := cand) hA hOrb
  have hEval :
      u W1 W2 (ballotUnitSub cand A' hA'orb) =
        u W1 W2 (ballotUnitSub cand A hA) :=
    hInv W1 W2 A W1 W2 A' hA hOrb
  simpa [Subsingleton.elim hA'orb hA'] using hEval

lemma diag_zero_of_orbit_antisym
    (cand : Finset C) (k : ℕ)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hInv :
      ∀ W1 W2 A W1' W2' A' : Finset C,
        ∀ hA : A ∈ ballotSpaceC cand,
        ∀ hOrb : S1Orbit cand W1 W2 A W1' W2' A',
          u W1' W2' (ballotUnitSub cand A' (S1Orbit.ballot_mem (cand := cand) hA hOrb)) =
            u W1 W2 (ballotUnitSub cand A hA))
    (hAnti :
      ∀ W1 W2 A : Finset C, ∀ hA : A ∈ ballotSpaceC cand,
        u W1 W2 (ballotUnitSub cand A hA) =
          -u W2 W1 (ballotUnitSub cand A hA))
    {W1 W2 A : Finset C}
    (hW1 : W1 ∈ CommitteesC cand k) (hW2 : W2 ∈ CommitteesC cand k)
    (hA : A ∈ ballotSpaceC cand)
    (hDiff : (W1 \ W2).card = 1)
    (hEq : (A ∩ W1).card = (A ∩ W2).card) :
    u W1 W2 (ballotUnitSub cand A hA) = 0 := by
  have hSwapOrb : S1Orbit cand W1 W2 A W2 W1 A :=
    S1Orbit_swap_of_card_one_eqCounts (cand := cand) (k := k)
      (hW1 := hW1) (hW2 := hW2) (hA := hA) (hDiff := hDiff) (hEq := hEq)
  have hAorb : A ∈ ballotSpaceC cand := S1Orbit.ballot_mem (cand := cand) hA hSwapOrb
  have hSwapEval :
      u W2 W1 (ballotUnitSub cand A hA) = u W1 W2 (ballotUnitSub cand A hA) := by
    have hSwapEval' :
        u W2 W1 (ballotUnitSub cand A hAorb) = u W1 W2 (ballotUnitSub cand A hA) :=
      hInv W1 W2 A W2 W1 A hA hSwapOrb
    simpa [Subsingleton.elim hAorb hA] using hSwapEval'
  have hAntiEval :
      u W1 W2 (ballotUnitSub cand A hA) = -u W2 W1 (ballotUnitSub cand A hA) :=
    hAnti W1 W2 A hA
  have hSelfNeg :
      u W1 W2 (ballotUnitSub cand A hA) = -u W1 W2 (ballotUnitSub cand A hA) := by
    calc
      u W1 W2 (ballotUnitSub cand A hA) = -u W2 W1 (ballotUnitSub cand A hA) := hAntiEval
      _ = -u W1 W2 (ballotUnitSub cand A hA) := by simpa [hSwapEval]
  linarith

lemma count_invariance_of_orbit_antisym
    (cand : Finset C) (k : ℕ)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hInv :
      ∀ W1 W2 A W1' W2' A' : Finset C,
        ∀ hA : A ∈ ballotSpaceC cand,
        ∀ hOrb : S1Orbit cand W1 W2 A W1' W2' A',
          u W1' W2' (ballotUnitSub cand A' (S1Orbit.ballot_mem (cand := cand) hA hOrb)) =
            u W1 W2 (ballotUnitSub cand A hA))
    (hAnti :
      ∀ W1 W2 A : Finset C, ∀ hA : A ∈ ballotSpaceC cand,
        u W1 W2 (ballotUnitSub cand A hA) =
          -u W2 W1 (ballotUnitSub cand A hA))
    {W1 W2 A A' : Finset C}
    (hW1 : W1 ∈ CommitteesC cand k) (hW2 : W2 ∈ CommitteesC cand k)
    (hA : A ∈ ballotSpaceC cand) (hA' : A' ∈ ballotSpaceC cand)
    (hDiff : (W1 \ W2).card = 1)
    (hCard : A.card = A'.card)
    (h1 : (A ∩ W1).card = (A' ∩ W1).card)
    (h2 : (A ∩ W2).card = (A' ∩ W2).card) :
    u W1 W2 (ballotUnitSub cand A' hA') =
      u W1 W2 (ballotUnitSub cand A hA) := by
  by_cases hNe : (A ∩ W1).card ≠ (A ∩ W2).card
  · exact offdiag_count_invariance_of_orbit_invariance
      (cand := cand) (k := k) (u := u) (hInv := hInv)
      (hW1 := hW1) (hW2 := hW2) (hA := hA) (hA' := hA')
      (hDiff := hDiff) (hCard := hCard) (h1 := h1) (h2 := h2) (hNe := hNe)
  · have hEqA : (A ∩ W1).card = (A ∩ W2).card := by exact not_not.mp hNe
    have hEqA' : (A' ∩ W1).card = (A' ∩ W2).card := by
      simpa [h1, h2] using hEqA
    have hZeroA : u W1 W2 (ballotUnitSub cand A hA) = 0 :=
      diag_zero_of_orbit_antisym (cand := cand) (k := k) (u := u)
        (hInv := hInv) (hAnti := hAnti) (hW1 := hW1) (hW2 := hW2)
        (hA := hA) (hDiff := hDiff) (hEq := hEqA)
    have hZeroA' : u W1 W2 (ballotUnitSub cand A' hA') = 0 :=
      diag_zero_of_orbit_antisym (cand := cand) (k := k) (u := u)
        (hInv := hInv) (hAnti := hAnti) (hW1 := hW1) (hW2 := hW2)
        (hA := hA') (hDiff := hDiff) (hEq := hEqA')
    calc
      u W1 W2 (ballotUnitSub cand A' hA') = 0 := hZeroA'
      _ = u W1 W2 (ballotUnitSub cand A hA) := by simpa [hZeroA]

lemma exists_perm_map_committee_pair_card_one
    (cand : Finset C) (k : ℕ)
    {W1 W2 W1' W2' : Finset C}
    (hW1 : W1 ∈ CommitteesC cand k) (hW2 : W2 ∈ CommitteesC cand k)
    (hW1' : W1' ∈ CommitteesC cand k) (hW2' : W2' ∈ CommitteesC cand k)
    (hDiff : (W1 \ W2).card = 1) (hDiff' : (W1' \ W2').card = 1) :
    ∃ τ : Equiv.Perm C,
      permuteCommittee τ W1 = W1' ∧
      permuteCommittee τ W2 = W2' ∧
      cand.image τ = cand ∧
      (∀ x, x ∉ cand → τ x = x) := by
  rcases (mem_CommitteesC_iff (cand := cand) (W := W1) (k := k)).1 hW1 with ⟨hW1sub, hW1card⟩
  rcases (mem_CommitteesC_iff (cand := cand) (W := W1') (k := k)).1 hW1' with
    ⟨hW1'sub, hW1'card⟩
  rcases exists_perm_map_inside (B := cand) (A1 := W1) (A2 := W1')
      (hA1 := hW1sub) (hA2 := hW1'sub) (by omega) with
    ⟨τ0, hτ0W1, hCand0, hfix0⟩
  let W2'' : Finset C := permuteCommittee τ0 W2
  have hW2'' : W2'' ∈ CommitteesC cand k :=
    permuteCommittee_mem_CommitteesC_of_image (cand := cand) (k := k) (τ := τ0) hCand0 hW2
  have hDiff0 : (W1' \ W2'').card = 1 := by
    have h := card_sdiff_permuteCommittee (τ := τ0) (W1 := W1) (W2 := W2)
    have h' : (permuteCommittee τ0 W1 \ permuteCommittee τ0 W2).card = 1 := by
      simpa [hDiff] using h
    simpa [hτ0W1, W2''] using h'
  have hDiff0' : (W2'' \ W1').card = 1 := by
    have hsdiff := card_sdiff_eq_of_mem_CommitteesC (cand := cand) (k := k)
      (hW1 := hW1') (hW2 := hW2'')
    omega
  have hDiffT' : (W2' \ W1').card = 1 := by
    have hsdiff := card_sdiff_eq_of_mem_CommitteesC (cand := cand) (k := k)
      (hW1 := hW1') (hW2 := hW2')
    omega
  have hcardI : (W2'' ∩ W1').card = (W2' ∩ W1').card := by
    have hsdiffEq : (W2'' \ W1').card = (W2' \ W1').card := by omega
    exact card_inter_eq_of_mem_CommitteesC_card_sdiff_eq (cand := cand) (k := k)
      (hW1 := hW2'') (hW1' := hW2') (hsdiff := hsdiffEq)
  rcases exists_perm_map_inside (B := W1') (A1 := W2'' ∩ W1') (A2 := W2' ∩ W1')
      (hA1 := by intro x hx; exact (Finset.mem_inter.mp hx).2)
      (hA2 := by intro x hx; exact (Finset.mem_inter.mp hx).2)
      hcardI with
    ⟨ρ1, hρ1I, hB1img, hfix1⟩
  have hW1'perm1 : permuteCommittee ρ1 W1' = W1' := by
    simpa [permuteCommittee] using hB1img
  let W2m : Finset C := permuteCommittee ρ1 W2''
  have hW2m_eq : W2m = (W2' ∩ W1') ∪ (W2'' \ W1') := by
    calc
      W2m = permuteCommittee ρ1 (W2'' ∩ W1') ∪ (W2'' \ W1') := by
        simp [W2m, permuteCommittee_split_of_fix_outside (τ := ρ1) (A := W2'') (B := W1') hfix1]
      _ = (W2' ∩ W1') ∪ (W2'' \ W1') := by simpa [hρ1I]
  let B2 : Finset C := cand \ W1'
  have hB2sub : B2 ⊆ cand := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  rcases exists_perm_map_inside (B := B2) (A1 := W2'' \ W1') (A2 := W2' \ W1')
      (hA1 := by
        intro x hx
        have hxW2'' : x ∈ W2'' := (Finset.mem_sdiff.mp hx).1
        have hW2''sub : W2'' ⊆ cand := (mem_CommitteesC_iff (cand := cand) (W := W2'') (k := k)).1 hW2'' |>.1
        exact Finset.mem_sdiff.mpr ⟨hW2''sub hxW2'', (Finset.mem_sdiff.mp hx).2⟩)
      (hA2 := by
        intro x hx
        have hxW2' : x ∈ W2' := (Finset.mem_sdiff.mp hx).1
        have hW2'sub : W2' ⊆ cand := (mem_CommitteesC_iff (cand := cand) (W := W2') (k := k)).1 hW2' |>.1
        exact Finset.mem_sdiff.mpr ⟨hW2'sub hxW2', (Finset.mem_sdiff.mp hx).2⟩)
      (by omega) with
    ⟨ρ2, hρ2O, hB2img, hfix2⟩
  have hdisjW1'B2 : Disjoint W1' B2 := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxW1' hxB2
    exact (Finset.mem_sdiff.mp (by simpa [B2] using hxB2)).2 hxW1'
  have hW1'perm2 : permuteCommittee ρ2 W1' = W1' :=
    permuteCommittee_eq_self_of_fix_outside_disjoint (τ := ρ2) (W := W1') (B := B2)
      (hfix := hfix2) hdisjW1'B2
  have hW2midPartFix : permuteCommittee ρ2 (W2' ∩ W1') = (W2' ∩ W1') := by
    have hdisj : Disjoint (W2' ∩ W1') B2 := by
      exact Finset.disjoint_left.mpr (by
        intro x hxI hxB2
        exact (Finset.mem_sdiff.mp (by simpa [B2] using hxB2)).2 ((Finset.mem_inter.mp hxI).2))
    exact permuteCommittee_eq_self_of_fix_outside_disjoint (τ := ρ2) (W := W2' ∩ W1')
      (B := B2) (hfix := hfix2) hdisj
  have hW2permρ : permuteCommittee (ρ2 * ρ1) W2'' = W2' := by
    calc
      permuteCommittee (ρ2 * ρ1) W2''
          = permuteCommittee ρ2 (permuteCommittee ρ1 W2'') := by
              simp [permuteCommittee, Finset.image_image]
      _ = permuteCommittee ρ2 ((W2' ∩ W1') ∪ (W2'' \ W1')) := by
            simpa [W2m, hW2m_eq]
      _ = permuteCommittee ρ2 (W2' ∩ W1') ∪ permuteCommittee ρ2 (W2'' \ W1') := by
            simp [permuteCommittee, Finset.image_union]
      _ = (W2' ∩ W1') ∪ (W2' \ W1') := by simpa [hW2midPartFix, hρ2O]
      _ = W2' := by
            ext x
            by_cases hxW1' : x ∈ W1' <;> simp [hxW1']
  have hW1permρ : permuteCommittee (ρ2 * ρ1) W1' = W1' := by
    calc
      permuteCommittee (ρ2 * ρ1) W1'
          = permuteCommittee ρ2 (permuteCommittee ρ1 W1') := by
              simp [permuteCommittee, Finset.image_image]
      _ = permuteCommittee ρ2 W1' := by simpa [hW1'perm1]
      _ = W1' := hW1'perm2
  let τ : Equiv.Perm C := (ρ2 * ρ1) * τ0
  have hτW1 : permuteCommittee τ W1 = W1' := by
    calc
      permuteCommittee τ W1
          = permuteCommittee (ρ2 * ρ1) (permuteCommittee τ0 W1) := by
              simp [τ, permuteCommittee, Finset.image_image]
      _ = permuteCommittee (ρ2 * ρ1) W1' := by simpa [hτ0W1]
      _ = W1' := hW1permρ
  have hτW2 : permuteCommittee τ W2 = W2' := by
    calc
      permuteCommittee τ W2
          = permuteCommittee (ρ2 * ρ1) (permuteCommittee τ0 W2) := by
              simp [τ, permuteCommittee, Finset.image_image]
      _ = permuteCommittee (ρ2 * ρ1) W2'' := by simp [W2'']
      _ = W2' := hW2permρ
  have hCandρ : cand.image (ρ2 * ρ1) = cand := by
    have hCand1 : cand.image ρ1 = cand :=
      image_cand_of_fix_outside_subset (cand := cand) (B := W1') (τ := ρ1)
        hW1'sub hB1img hfix1
    have hCand2 : cand.image ρ2 = cand :=
      image_cand_of_fix_outside_subset (cand := cand) (B := B2) (τ := ρ2)
        hB2sub hB2img hfix2
    calc
      cand.image (ρ2 * ρ1) = (cand.image ρ1).image ρ2 := by
        simp [Finset.image_image]
      _ = cand.image ρ2 := by simp [hCand1]
      _ = cand := hCand2
  have hCandτ : cand.image τ = cand := by
    calc
      cand.image τ = (cand.image τ0).image (ρ2 * ρ1) := by
        simp [τ, Finset.image_image]
      _ = cand.image (ρ2 * ρ1) := by simpa [hCand0]
      _ = cand := hCandρ
  have hfixτ : ∀ x, x ∉ cand → τ x = x := by
    intro x hx
    have hxW1' : x ∉ W1' := fun hxW1' => hx (hW1'sub hxW1')
    have hxB2 : x ∉ B2 := by
      intro hxB2
      exact hx (Finset.mem_sdiff.mp (by simpa [B2] using hxB2)).1
    have h0 : τ0 x = x := hfix0 x hx
    have h1 : ρ1 x = x := hfix1 x hxW1'
    have h2 : ρ2 x = x := hfix2 x hxB2
    simp [τ, h0, h1, h2]
  exact ⟨τ, hτW1, hτW2, hCandτ, hfixτ⟩

lemma cross_pair_count_invariance_of_orbit_antisym
    (cand : Finset C) (k : ℕ)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hInv :
      ∀ W1 W2 A W1' W2' A' : Finset C,
        ∀ hA : A ∈ ballotSpaceC cand,
        ∀ hOrb : S1Orbit cand W1 W2 A W1' W2' A',
          u W1' W2' (ballotUnitSub cand A' (S1Orbit.ballot_mem (cand := cand) hA hOrb)) =
            u W1 W2 (ballotUnitSub cand A hA))
    (hAnti :
      ∀ W1 W2 A : Finset C, ∀ hA : A ∈ ballotSpaceC cand,
        u W1 W2 (ballotUnitSub cand A hA) =
          -u W2 W1 (ballotUnitSub cand A hA))
    {W1 W2 W1' W2' A A' : Finset C}
    (hW1 : W1 ∈ CommitteesC cand k) (hW2 : W2 ∈ CommitteesC cand k)
    (hW1' : W1' ∈ CommitteesC cand k) (hW2' : W2' ∈ CommitteesC cand k)
    (hA : A ∈ ballotSpaceC cand) (hA' : A' ∈ ballotSpaceC cand)
    (hDiff : (W1 \ W2).card = 1) (hDiff' : (W1' \ W2').card = 1)
    (hCard : A.card = A'.card)
    (h1 : (A ∩ W1).card = (A' ∩ W1').card)
    (h2 : (A ∩ W2).card = (A' ∩ W2').card) :
    u W1' W2' (ballotUnitSub cand A' hA') =
      u W1 W2 (ballotUnitSub cand A hA) := by
  rcases exists_perm_map_committee_pair_card_one (cand := cand) (k := k)
      (hW1 := hW1) (hW2 := hW2) (hW1' := hW1') (hW2' := hW2')
      (hDiff := hDiff) (hDiff' := hDiff') with
    ⟨τ, hτW1, hτW2, hCand, hfix⟩
  let Aτ : Finset C := permuteCommittee τ A
  have hOrb : S1Orbit cand W1 W2 A W1' W2' Aτ :=
    S1Orbit_of_perm_fix_outside (cand := cand)
      (W1 := W1) (W2 := W2) (A := A) (W1' := W1') (W2' := W2') (A' := Aτ)
      (τ := τ) hCand hfix (by simpa using hτW1.symm) (by simpa using hτW2.symm) rfl
  have hAτ : Aτ ∈ ballotSpaceC cand := S1Orbit.ballot_mem (cand := cand) hA hOrb
  have hEvalOrb :
      u W1' W2' (ballotUnitSub cand Aτ hAτ) = u W1 W2 (ballotUnitSub cand A hA) :=
    hInv W1 W2 A W1' W2' Aτ hA hOrb
  have hCardAτ : Aτ.card = A'.card := by
    calc
      Aτ.card = A.card := by
        simpa [Aτ, permuteCommittee] using
          Finset.card_image_of_injective (s := A) (f := τ) τ.injective
      _ = A'.card := hCard
  have h1Aτ : (Aτ ∩ W1').card = (A' ∩ W1').card := by
    calc
      (Aτ ∩ W1').card = (A ∩ W1).card := by
        simpa [Aτ, hτW1] using
          card_inter_permuteCommittee (τ := τ) (A := A) (B := W1)
      _ = (A' ∩ W1').card := h1
  have h2Aτ : (Aτ ∩ W2').card = (A' ∩ W2').card := by
    calc
      (Aτ ∩ W2').card = (A ∩ W2).card := by
        simpa [Aτ, hτW2] using
          card_inter_permuteCommittee (τ := τ) (A := A) (B := W2)
      _ = (A' ∩ W2').card := h2
  have hEvalCnt :
      u W1' W2' (ballotUnitSub cand A' hA') =
        u W1' W2' (ballotUnitSub cand Aτ hAτ) :=
    count_invariance_of_orbit_antisym (cand := cand) (k := k) (u := u)
      (hInv := hInv) (hAnti := hAnti)
      (hW1 := hW1') (hW2 := hW2') (hA := hAτ) (hA' := hA')
      (hDiff := hDiff') (hCard := hCardAτ) (h1 := h1Aτ) (h2 := h2Aτ)
  exact hEvalCnt.trans hEvalOrb

structure S1Witness (cand : Finset C) (k r x y : ℕ) where
  W1 : Finset C
  W2 : Finset C
  A : Finset C
  hW1 : W1 ∈ CommitteesC cand k
  hW2 : W2 ∈ CommitteesC cand k
  hA : A ∈ ballotSpaceC cand
  hDiff : (W1 \ W2).card = 1
  hCard : A.card = r
  h1 : (A ∩ W1).card = x
  h2 : (A ∩ W2).card = y

noncomputable def s1Value (cand : Finset C) (k : ℕ)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (r x y : ℕ) : ℝ := by
  classical
  exact
    if h : Nonempty (S1Witness cand k r x y) then
      let w := Classical.choice h
      u w.W1 w.W2 (ballotUnitSub cand w.A w.hA)
    else 0

lemma s1Value_eq_of_witness
    (cand : Finset C) (k : ℕ)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hCross :
      ∀ W1 W2 W1' W2' A A' : Finset C,
        W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k →
        W1' ∈ CommitteesC cand k → W2' ∈ CommitteesC cand k →
        (hA : A ∈ ballotSpaceC cand) → (hA' : A' ∈ ballotSpaceC cand) →
        (W1 \ W2).card = 1 → (W1' \ W2').card = 1 →
        A.card = A'.card →
        (A ∩ W1).card = (A' ∩ W1').card →
        (A ∩ W2).card = (A' ∩ W2').card →
        u W1' W2' (ballotUnitSub cand A' hA') =
          u W1 W2 (ballotUnitSub cand A hA))
    {r x y : ℕ} (w : S1Witness cand k r x y) :
    s1Value cand k u r x y = u w.W1 w.W2 (ballotUnitSub cand w.A w.hA) := by
  let hnon : Nonempty (S1Witness cand k r x y) := ⟨w⟩
  let w0 : S1Witness cand k r x y := Classical.choice hnon
  have hEq :
      u w0.W1 w0.W2 (ballotUnitSub cand w0.A w0.hA) =
        u w.W1 w.W2 (ballotUnitSub cand w.A w.hA) :=
    (hCross w0.W1 w0.W2 w.W1 w.W2 w0.A w.A
      w0.hW1 w0.hW2 w.hW1 w.hW2 w0.hA w.hA
      w0.hDiff w.hDiff
      (by simpa [w0.hCard, w.hCard])
      (by simpa [w0.h1, w.h1])
      (by simpa [w0.h2, w.h2])).symm
  simp [s1Value, hnon, w0, hEq]

lemma s1Value_zero_of_witness_diag
    (cand : Finset C) (k : ℕ)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hCross :
      ∀ W1 W2 W1' W2' A A' : Finset C,
        W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k →
        W1' ∈ CommitteesC cand k → W2' ∈ CommitteesC cand k →
        (hA : A ∈ ballotSpaceC cand) → (hA' : A' ∈ ballotSpaceC cand) →
        (W1 \ W2).card = 1 → (W1' \ W2').card = 1 →
        A.card = A'.card →
        (A ∩ W1).card = (A' ∩ W1').card →
        (A ∩ W2).card = (A' ∩ W2').card →
        u W1' W2' (ballotUnitSub cand A' hA') =
          u W1 W2 (ballotUnitSub cand A hA))
    (hDiag :
      ∀ W1 W2 A : Finset C,
        W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k →
        (hA : A ∈ ballotSpaceC cand) →
        (W1 \ W2).card = 1 →
        (A ∩ W1).card = (A ∩ W2).card →
        u W1 W2 (ballotUnitSub cand A hA) = 0)
    {r x : ℕ} (w : S1Witness cand k r x x) :
    s1Value cand k u r x x = 0 := by
  have hEq :
      s1Value cand k u r x x = u w.W1 w.W2 (ballotUnitSub cand w.A w.hA) :=
    s1Value_eq_of_witness (cand := cand) (k := k) (u := u) hCross w
  have hZero : u w.W1 w.W2 (ballotUnitSub cand w.A w.hA) = 0 :=
    hDiag w.W1 w.W2 w.A w.hW1 w.hW2 w.hA w.hDiff (by simpa [w.h1, w.h2])
  simpa [hEq] using hZero

lemma s1Value_antisym_of_witness
    (cand : Finset C) (k : ℕ)
    (u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand))
    (hCross :
      ∀ W1 W2 W1' W2' A A' : Finset C,
        W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k →
        W1' ∈ CommitteesC cand k → W2' ∈ CommitteesC cand k →
        (hA : A ∈ ballotSpaceC cand) → (hA' : A' ∈ ballotSpaceC cand) →
        (W1 \ W2).card = 1 → (W1' \ W2').card = 1 →
        A.card = A'.card →
        (A ∩ W1).card = (A' ∩ W1').card →
        (A ∩ W2).card = (A' ∩ W2').card →
        u W1' W2' (ballotUnitSub cand A' hA') =
          u W1 W2 (ballotUnitSub cand A hA))
    (hAnti :
      ∀ W1 W2 A : Finset C,
        (hA : A ∈ ballotSpaceC cand) →
        u W1 W2 (ballotUnitSub cand A hA) =
          -u W2 W1 (ballotUnitSub cand A hA))
    {r x y : ℕ} (w : S1Witness cand k r x y) :
    s1Value cand k u r x y = -s1Value cand k u r y x := by
  have hDiffSwap : (w.W2 \ w.W1).card = 1 := by
    have hsdiff := card_sdiff_eq_of_mem_CommitteesC (cand := cand) (k := k)
      (hW1 := w.hW1) (hW2 := w.hW2)
    calc
      (w.W2 \ w.W1).card = (w.W1 \ w.W2).card := hsdiff.symm
      _ = 1 := w.hDiff
  let wswap : S1Witness cand k r y x :=
    { W1 := w.W2
      W2 := w.W1
      A := w.A
      hW1 := w.hW2
      hW2 := w.hW1
      hA := w.hA
      hDiff := hDiffSwap
      hCard := w.hCard
      h1 := w.h2
      h2 := w.h1 }
  have hx : s1Value cand k u r x y = u w.W1 w.W2 (ballotUnitSub cand w.A w.hA) :=
    s1Value_eq_of_witness (cand := cand) (k := k) (u := u) hCross w
  have hy : s1Value cand k u r y x = u wswap.W1 wswap.W2 (ballotUnitSub cand wswap.A wswap.hA) :=
    s1Value_eq_of_witness (cand := cand) (k := k) (u := u) hCross wswap
  have hAntiEval :
      u w.W1 w.W2 (ballotUnitSub cand w.A w.hA) =
        -u w.W2 w.W1 (ballotUnitSub cand w.A w.hA) :=
    hAnti w.W1 w.W2 w.A w.hA
  have hy' : u w.W2 w.W1 (ballotUnitSub cand w.A w.hA) = s1Value cand k u r y x := by
    simpa [wswap] using hy.symm
  calc
    s1Value cand k u r x y = u w.W1 w.W2 (ballotUnitSub cand w.A w.hA) := hx
    _ = -u w.W2 w.W1 (ballotUnitSub cand w.A w.hA) := hAntiEval
    _ = -s1Value cand k u r y x := by simpa [hy']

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
        have hsymm1 : (1 : Equiv.Perm C).symm = 1 := rfl
        simp [σid, φ, liftCandPerm_one, permuteStrongDual_one, permuteCommittee, hsymm1]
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
      simpa [φ, ψ, permuteStrongDual] using hperm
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

lemma hyperplanes_with_lift_equivariance_eval (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      (∀ W1 W2 : Finset C, ∀ σ : Equiv.Perm (CandSubtype cand),
        let τ := liftCandPerm cand σ
        u (permuteCommittee τ W1) (permuteCommittee τ W2) =
          permuteStrongDual cand τ (liftCandPerm_image (cand := cand) (σ := σ)) (u W1 W2)) ∧
      (∀ W1 W2 : Finset C, ∀ σ : Equiv.Perm (CandSubtype cand), ∀ v : ballotSubmodule cand,
        let τ := liftCandPerm cand σ
        u (permuteCommittee τ W1) (permuteCommittee τ W2)
          ⟨permuteVectorR τ (v : VectorR C), by
            have h := IsBallotVector.permuteR (cand := cand) (τ := τ)
              (v := (v : VectorR C)) v.property
            have hτ : cand.image τ = cand := by
              simpa [τ] using liftCandPerm_image (cand := cand) (σ := σ)
            simpa [ballotSubmodule, hτ] using h⟩
          = u W1 W2 v) := by
  rcases hyperplanes_with_lift_equivariance (f := f) (k := k) (cand := cand) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (hnon := hnon) with
    ⟨u, _hsep, _hsym, _hpoly, hequiv⟩
  refine ⟨u, hequiv, ?_⟩
  intro W1 W2 σ v
  exact lift_equivariance_apply (cand := cand) (u := u) (hequiv := hequiv)
    (W1 := W1) (W2 := W2) (σ := σ) (v := v)

lemma hyperplanes_with_lift_equivariance_ballotUnit (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      (∀ W1 W2 : Finset C, ∀ σ : Equiv.Perm (CandSubtype cand), ∀ A : Finset C,
          ∀ hA : A ∈ ballotSpaceC cand,
          let τ := liftCandPerm cand σ
          u (permuteCommittee τ W1) (permuteCommittee τ W2)
            (ballotUnitSub cand (permuteCommittee τ A)
              (mem_ballotSpaceC_permuteCommittee_lift (cand := cand) (A := A) (σ := σ) hA))
            = u W1 W2 (ballotUnitSub cand A hA)) := by
  rcases hyperplanes_with_lift_equivariance (f := f) (k := k) (cand := cand) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (hnon := hnon) with
    ⟨u, _hsep, _hsym, _hpoly, hequiv⟩
  refine ⟨u, ?_⟩
  intro W1 W2 σ A hA
  exact lift_equivariance_apply_ballotUnit (cand := cand) (u := u) (hequiv := hequiv)
    (W1 := W1) (W2 := W2) (A := A) (σ := σ) hA

lemma hyperplanes_with_lift_ballotUnit_structure (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      (∀ W1 W2 A W1' W2' A' : Finset C, ∀ σ : Equiv.Perm (CandSubtype cand),
        ∀ hA : A ∈ ballotSpaceC cand,
        W1' = permuteCommittee (liftCandPerm cand σ) W1 →
        W2' = permuteCommittee (liftCandPerm cand σ) W2 →
        ∀ hA' : A' = permuteCommittee (liftCandPerm cand σ) A,
          u W1' W2'
            (ballotUnitSub cand A' (by
              simpa [hA'] using mem_ballotSpaceC_permuteCommittee_lift
                (cand := cand) (A := A) (σ := σ) hA))
            = u W1 W2 (ballotUnitSub cand A hA)) ∧
      (∀ W1 W2 A : Finset C, ∀ hA : A ∈ ballotSpaceC cand,
        u W1 W2 (ballotUnitSub cand A hA) =
          -u W2 W1 (ballotUnitSub cand A hA)) := by
  rcases hyperplanes_with_lift_equivariance (f := f) (k := k) (cand := cand) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (hnon := hnon) with
    ⟨u, _hsep, hsym, _hpoly, hequiv⟩
  refine ⟨u, ?_, ?_⟩
  · intro W1 W2 A W1' W2' A' σ hA hW1' hW2' hA'
    exact lift_equivariance_apply_ballotUnit_of_maps (cand := cand) (u := u) (hequiv := hequiv)
      (W1 := W1) (W2 := W2) (A := A) (W1' := W1') (W2' := W2') (A' := A')
      (σ := σ) (hA := hA) (hW1' := hW1') (hW2' := hW2') (hA' := hA')
  · intro W1 W2 A hA
    exact antisym_apply_ballotUnit (cand := cand) (u := u) (hsym := hsym)
      (W1 := W1) (W2 := W2) (A := A) hA

lemma hyperplanes_with_lift_ballotUnit_orbit_invariance (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      (∀ W1 W2 A W1' W2' A' : Finset C,
        ∀ hA : A ∈ ballotSpaceC cand,
        ∀ hOrb : S1Orbit cand W1 W2 A W1' W2' A',
          u W1' W2' (ballotUnitSub cand A' (S1Orbit.ballot_mem (cand := cand) hA hOrb)) =
            u W1 W2 (ballotUnitSub cand A hA)) ∧
      (∀ W1 W2 A : Finset C, ∀ hA : A ∈ ballotSpaceC cand,
        u W1 W2 (ballotUnitSub cand A hA) =
          -u W2 W1 (ballotUnitSub cand A hA)) := by
  rcases hyperplanes_with_lift_ballotUnit_structure (f := f) (k := k) (cand := cand) (hne := hne)
      (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc) (hwf := hwf)
      (hnon := hnon) with
    ⟨u, horbit, hanti⟩
  refine ⟨u, ?_, hanti⟩
  intro W1 W2 A W1' W2' A' hA hOrb
  rcases hOrb with ⟨σ, hW1', hW2', hA'⟩
  exact horbit W1 W2 A W1' W2' A' σ hA hW1' hW2' hA'

lemma hyperplanes_with_lift_ballotUnit_stabilizer (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f) (hcons : Rule.Consistent f)
    (hneu : Rule.Neutral f) (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      ∀ W1 W2 A A' : Finset C, ∀ hA : A ∈ ballotSpaceC cand,
        ∀ hOrb : S1Orbit cand W1 W2 A W1 W2 A',
          u W1 W2 (ballotUnitSub cand A' (S1Orbit.ballot_mem (cand := cand) hA hOrb)) =
            u W1 W2 (ballotUnitSub cand A hA) := by
  rcases hyperplanes_with_lift_ballotUnit_orbit_invariance (f := f) (k := k) (cand := cand)
      (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
      (hwf := hwf) (hnon := hnon) with
    ⟨u, hInv, _hAnti⟩
  refine ⟨u, ?_⟩
  intro W1 W2 A A' hA hOrb
  exact hInv W1 W2 A W1 W2 A' hA hOrb

lemma hyperplanes_with_lift_ballotUnit_block_count_invariance
    (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      ∀ W1 W2 A A' : Finset C,
        ∀ _hW1 : W1 ∈ CommitteesC cand k,
        ∀ _hW2 : W2 ∈ CommitteesC cand k,
        ∀ hA : A ∈ ballotSpaceC cand,
        ∀ hA' : A' ∈ ballotSpaceC cand,
        (A ∩ (W1 ∩ W2)).card = (A' ∩ (W1 ∩ W2)).card →
        (A ∩ (W1 \ W2)).card = (A' ∩ (W1 \ W2)).card →
        (A ∩ (W2 \ W1)).card = (A' ∩ (W2 \ W1)).card →
        (A ∩ (cand \ (W1 ∪ W2))).card = (A' ∩ (cand \ (W1 ∪ W2))).card →
        u W1 W2 (ballotUnitSub cand A' hA') =
          u W1 W2 (ballotUnitSub cand A hA) := by
  rcases hyperplanes_with_lift_ballotUnit_stabilizer (f := f) (k := k) (cand := cand)
      (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu) (hbc := hbc)
      (hwf := hwf) (hnon := hnon) with
    ⟨u, hStab⟩
  refine ⟨u, ?_⟩
  intro W1 W2 A A' hW1 hW2 hA hA' hI hX hY hO
  have hOrb : S1Orbit cand W1 W2 A W1 W2 A' :=
    S1Orbit_stabilizer_of_block_card_eq (cand := cand) (k := k) (hW1 := hW1) (hW2 := hW2)
      (hA := hA) (hA' := hA') (hI := hI) (hX := hX) (hY := hY) (hO := hO)
  have hA'orb : A' ∈ ballotSpaceC cand := S1Orbit.ballot_mem (cand := cand) hA hOrb
  have hEval :
      u W1 W2 (ballotUnitSub cand A' hA'orb) =
        u W1 W2 (ballotUnitSub cand A hA) :=
    hStab W1 W2 A A' hA hOrb
  simpa [Subsingleton.elim hA'orb hA'] using hEval

lemma hyperplanes_with_lift_ballotUnit_offdiag_count_invariance
    (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      ∀ W1 W2 A A' : Finset C,
        ∀ _hW1 : W1 ∈ CommitteesC cand k,
        ∀ _hW2 : W2 ∈ CommitteesC cand k,
        ∀ hA : A ∈ ballotSpaceC cand,
        ∀ hA' : A' ∈ ballotSpaceC cand,
        (W1 \ W2).card = 1 →
        A.card = A'.card →
        (A ∩ W1).card = (A' ∩ W1).card →
        (A ∩ W2).card = (A' ∩ W2).card →
        (A ∩ W1).card ≠ (A ∩ W2).card →
        u W1 W2 (ballotUnitSub cand A' hA') =
          u W1 W2 (ballotUnitSub cand A hA) := by
  rcases hyperplanes_with_lift_ballotUnit_block_count_invariance
      (f := f) (k := k) (cand := cand) (hne := hne) (hanon := hanon) (hcons := hcons)
      (hneu := hneu) (hbc := hbc) (hwf := hwf) (hnon := hnon) with
    ⟨u, hBlk⟩
  refine ⟨u, ?_⟩
  intro W1 W2 A A' hW1 hW2 hA hA' hDiff hCard h1 h2 hNe
  rcases block_counts_offdiag (cand := cand) (k := k) (hW1 := hW1) (hW2 := hW2) (hA := hA)
      (hA' := hA') (hDiff := hDiff) (hCard := hCard) (h1 := h1) (h2 := h2) (hNe := hNe) with
    ⟨hI, hX, hY, hO⟩
  exact hBlk W1 W2 A A' hW1 hW2 hA hA' hI hX hY hO

lemma hyperplanes_with_lift_ballotUnit_diag_zero
    (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      ∀ W1 W2 A : Finset C,
        ∀ _hW1 : W1 ∈ CommitteesC cand k,
        ∀ _hW2 : W2 ∈ CommitteesC cand k,
        ∀ hA : A ∈ ballotSpaceC cand,
        (W1 \ W2).card = 1 →
        (A ∩ W1).card = (A ∩ W2).card →
        u W1 W2 (ballotUnitSub cand A hA) = 0 := by
  rcases hyperplanes_with_lift_ballotUnit_orbit_invariance (f := f) (k := k) (cand := cand)
      (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu)
      (hbc := hbc) (hwf := hwf) (hnon := hnon) with
    ⟨u, hInv, hAnti⟩
  refine ⟨u, ?_⟩
  intro W1 W2 A hW1 hW2 hA hDiff hEq
  exact diag_zero_of_orbit_antisym (cand := cand) (k := k) (u := u)
    (hInv := hInv) (hAnti := hAnti)
    (hW1 := hW1) (hW2 := hW2) (hA := hA)
    (hDiff := hDiff) (hEq := hEq)

lemma hyperplanes_with_lift_ballotUnit_s1_count_invariance
    (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      ∀ W1 W2 A A' : Finset C,
        ∀ _hW1 : W1 ∈ CommitteesC cand k,
        ∀ _hW2 : W2 ∈ CommitteesC cand k,
        ∀ hA : A ∈ ballotSpaceC cand,
        ∀ hA' : A' ∈ ballotSpaceC cand,
        (W1 \ W2).card = 1 →
        A.card = A'.card →
        (A ∩ W1).card = (A' ∩ W1).card →
        (A ∩ W2).card = (A' ∩ W2).card →
        u W1 W2 (ballotUnitSub cand A' hA') =
          u W1 W2 (ballotUnitSub cand A hA) := by
  rcases hyperplanes_with_lift_ballotUnit_orbit_invariance (f := f) (k := k) (cand := cand)
      (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu)
      (hbc := hbc) (hwf := hwf) (hnon := hnon) with
    ⟨u, hInv, hAnti⟩
  refine ⟨u, ?_⟩
  intro W1 W2 A A' hW1 hW2 hA hA' hDiff hCard h1 h2
  exact count_invariance_of_orbit_antisym (cand := cand) (k := k) (u := u)
    (hInv := hInv) (hAnti := hAnti)
    (hW1 := hW1) (hW2 := hW2) (hA := hA) (hA' := hA')
    (hDiff := hDiff) (hCard := hCard) (h1 := h1) (h2 := h2)

lemma hyperplanes_with_lift_ballotUnit_s1_cross_pair_count_invariance
    (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      ∀ W1 W2 W1' W2' A A' : Finset C,
        ∀ _hW1 : W1 ∈ CommitteesC cand k,
        ∀ _hW2 : W2 ∈ CommitteesC cand k,
        ∀ _hW1' : W1' ∈ CommitteesC cand k,
        ∀ _hW2' : W2' ∈ CommitteesC cand k,
        ∀ hA : A ∈ ballotSpaceC cand,
        ∀ hA' : A' ∈ ballotSpaceC cand,
        (W1 \ W2).card = 1 →
        (W1' \ W2').card = 1 →
        A.card = A'.card →
        (A ∩ W1).card = (A' ∩ W1').card →
        (A ∩ W2).card = (A' ∩ W2').card →
        u W1' W2' (ballotUnitSub cand A' hA') =
          u W1 W2 (ballotUnitSub cand A hA) := by
  rcases hyperplanes_with_lift_ballotUnit_orbit_invariance (f := f) (k := k) (cand := cand)
      (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu)
      (hbc := hbc) (hwf := hwf) (hnon := hnon) with
    ⟨u, hInv, hAnti⟩
  refine ⟨u, ?_⟩
  intro W1 W2 W1' W2' A A' hW1 hW2 hW1' hW2' hA hA' hDiff hDiff' hCard h1 h2
  exact cross_pair_count_invariance_of_orbit_antisym (cand := cand) (k := k) (u := u)
    (hInv := hInv) (hAnti := hAnti)
    (hW1 := hW1) (hW2 := hW2) (hW1' := hW1') (hW2' := hW2')
    (hA := hA) (hA' := hA')
    (hDiff := hDiff) (hDiff' := hDiff')
    (hCard := hCard) (h1 := h1) (h2 := h2)

lemma hyperplanes_with_lift_ballotUnit_s1_functions
    (f : Rule C) (k : ℕ) (cand : Finset C)
    (hne : (ballotSpaceC cand).Nonempty) (hanon : Rule.Anonymous f)
    (hcons : Rule.Consistent f) (hneu : Rule.Neutral f)
    (hbc : Rule.BallotCountInvariant f cand) (hwf : Rule.WellFormed f k)
    (hnon : Rule.NonImposing f cand k) :
    ∃ u : Finset C → Finset C → StrongDual ℝ (ballotSubmodule cand),
      ∀ r : ℕ, ∃ s : ℕ → ℕ → ℝ,
        (∀ W1 W2 A : Finset C,
          ∀ _hW1 : W1 ∈ CommitteesC cand k,
          ∀ _hW2 : W2 ∈ CommitteesC cand k,
          ∀ hA : A ∈ ballotSpaceC cand,
          (W1 \ W2).card = 1 →
          A.card = r →
          u W1 W2 (ballotUnitSub cand A hA) =
            s (A ∩ W1).card (A ∩ W2).card) ∧
        (∀ W1 W2 A : Finset C,
          ∀ _hW1 : W1 ∈ CommitteesC cand k,
          ∀ _hW2 : W2 ∈ CommitteesC cand k,
          ∀ _hA : A ∈ ballotSpaceC cand,
          (W1 \ W2).card = 1 →
          A.card = r →
          (A ∩ W1).card = (A ∩ W2).card →
          s (A ∩ W1).card (A ∩ W2).card = 0) ∧
        (∀ W1 W2 A : Finset C,
          ∀ _hW1 : W1 ∈ CommitteesC cand k,
          ∀ _hW2 : W2 ∈ CommitteesC cand k,
          ∀ _hA : A ∈ ballotSpaceC cand,
          (W1 \ W2).card = 1 →
          A.card = r →
          s (A ∩ W1).card (A ∩ W2).card =
            -s (A ∩ W2).card (A ∩ W1).card) := by
  rcases hyperplanes_with_lift_ballotUnit_orbit_invariance (f := f) (k := k) (cand := cand)
      (hne := hne) (hanon := hanon) (hcons := hcons) (hneu := hneu)
      (hbc := hbc) (hwf := hwf) (hnon := hnon) with
    ⟨u, hInv, hAnti⟩
  have hCross :
      ∀ W1 W2 W1' W2' A A' : Finset C,
        W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k →
        W1' ∈ CommitteesC cand k → W2' ∈ CommitteesC cand k →
        (hA0 : A ∈ ballotSpaceC cand) → (hA1 : A' ∈ ballotSpaceC cand) →
        (W1 \ W2).card = 1 → (W1' \ W2').card = 1 →
        A.card = A'.card →
        (A ∩ W1).card = (A' ∩ W1').card →
        (A ∩ W2).card = (A' ∩ W2').card →
        u W1' W2' (ballotUnitSub cand A' hA1) =
          u W1 W2 (ballotUnitSub cand A hA0) := by
    intro W1 W2 W1' W2' A A' hW1 hW2 hW1' hW2' hA0 hA1 hD hD' hC hX hY
    exact cross_pair_count_invariance_of_orbit_antisym (cand := cand) (k := k) (u := u)
      (hInv := hInv) (hAnti := hAnti)
      (hW1 := hW1) (hW2 := hW2) (hW1' := hW1') (hW2' := hW2')
      (hA := hA0) (hA' := hA1)
      (hDiff := hD) (hDiff' := hD')
      (hCard := hC) (h1 := hX) (h2 := hY)
  have hDiag :
      ∀ W1 W2 A : Finset C,
        W1 ∈ CommitteesC cand k → W2 ∈ CommitteesC cand k →
        (hA : A ∈ ballotSpaceC cand) →
        (W1 \ W2).card = 1 →
        (A ∩ W1).card = (A ∩ W2).card →
        u W1 W2 (ballotUnitSub cand A hA) = 0 := by
    intro W1 W2 A hW1 hW2 hA hD hEq
    exact diag_zero_of_orbit_antisym (cand := cand) (k := k) (u := u)
      (hInv := hInv) (hAnti := hAnti)
      (hW1 := hW1) (hW2 := hW2) (hA := hA) (hDiff := hD) (hEq := hEq)
  refine ⟨u, ?_⟩
  intro r
  let s : ℕ → ℕ → ℝ := fun x y => s1Value cand k u r x y
  have hRep :
      ∀ W1 W2 A : Finset C,
        ∀ hW1 : W1 ∈ CommitteesC cand k,
        ∀ hW2 : W2 ∈ CommitteesC cand k,
        ∀ hA : A ∈ ballotSpaceC cand,
        (W1 \ W2).card = 1 →
        A.card = r →
        u W1 W2 (ballotUnitSub cand A hA) =
          s (A ∩ W1).card (A ∩ W2).card := by
    intro W1 W2 A hW1 hW2 hA hDiff hCard
    let w : S1Witness cand k r (A ∩ W1).card (A ∩ W2).card :=
      { W1 := W1
        W2 := W2
        A := A
        hW1 := hW1
        hW2 := hW2
        hA := hA
        hDiff := hDiff
        hCard := hCard
        h1 := rfl
        h2 := rfl }
    have hRepW := s1Value_eq_of_witness (cand := cand) (k := k) (u := u) hCross w
    simpa [s, w] using hRepW.symm
  have hZero :
      ∀ W1 W2 A : Finset C,
        ∀ hW1 : W1 ∈ CommitteesC cand k,
        ∀ hW2 : W2 ∈ CommitteesC cand k,
        ∀ hA : A ∈ ballotSpaceC cand,
        (W1 \ W2).card = 1 →
        A.card = r →
        (A ∩ W1).card = (A ∩ W2).card →
        s (A ∩ W1).card (A ∩ W2).card = 0 := by
    intro W1 W2 A hW1 hW2 hA hDiff hCard hEq
    have hU0 : u W1 W2 (ballotUnitSub cand A hA) = 0 :=
      hDiag W1 W2 A hW1 hW2 hA hDiff hEq
    have hUrep : u W1 W2 (ballotUnitSub cand A hA) =
        s (A ∩ W1).card (A ∩ W2).card :=
      hRep W1 W2 A hW1 hW2 hA hDiff hCard
    calc
      s (A ∩ W1).card (A ∩ W2).card = u W1 W2 (ballotUnitSub cand A hA) := hUrep.symm
      _ = 0 := hU0
  have hAsym :
      ∀ W1 W2 A : Finset C,
        ∀ hW1 : W1 ∈ CommitteesC cand k,
        ∀ hW2 : W2 ∈ CommitteesC cand k,
        ∀ hA : A ∈ ballotSpaceC cand,
        (W1 \ W2).card = 1 →
        A.card = r →
        s (A ∩ W1).card (A ∩ W2).card =
          -s (A ∩ W2).card (A ∩ W1).card := by
    intro W1 W2 A hW1 hW2 hA hDiff hCard
    let w : S1Witness cand k r (A ∩ W1).card (A ∩ W2).card :=
      { W1 := W1
        W2 := W2
        A := A
        hW1 := hW1
        hW2 := hW2
        hA := hA
        hDiff := hDiff
        hCard := hCard
        h1 := rfl
        h2 := rfl }
    have hA0 := s1Value_antisym_of_witness (cand := cand) (k := k) (u := u)
      hCross (fun W1 W2 A hA => hAnti W1 W2 A hA) w
    simpa [s, w] using hA0
  exact ⟨s, hRep, hZero, hAsym⟩

end DongLederer
