import ABCVoting.Existence.CoreFewVoters.Normality.Reductions.Residual

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

theorem residual_card_five_k_three_utility_lt_degree_of_integralizable_deletions
    (inst : ABCInstance V C k) (u : V → ℤ)
    (x : TypeFractionalCommittee V)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hunonneg : ∀ i : V, 0 ≤ u i)
    (hxfeas : IsTypeFractionalFeasibleTotal inst x)
    (hxu : ∀ i : V, (u i : ℝ) ≤ typeFractionalUtility x i)
    (hone : IsZeroOneSupply inst)
    (hxstrict : ∀ R : Finset V, R ∈ availableTypes inst → 0 < x R ∧ x R < 1)
    (hdelete :
      ∀ i0 : V, u i0 = 0 → TypeIntegralizable (deleteVoterInstance inst i0))
    (hcount5 : availableTypeCount inst = 5)
    (hno_cert : ¬ ∃ S : Finset (Finset V),
      S ⊆ availableTypes inst ∧
      S.card ≤ k ∧
      ∀ i : V,
        u i ≤ (((S.filter fun R => i ∈ R).card : ℕ) : ℤ)) :
    ∀ i : V, u i < (voterTypeDegree inst i : ℤ) := by
  have hle_sub : ∀ i : V, u i ≤ ((voterTypeDegree inst i - 1 : ℕ) : ℤ) :=
    utility_le_degree_sub_one_of_strict_witness inst u x hunonneg hxfeas hxu hxstrict
  have hge_one : ∀ i : V, 1 ≤ u i :=
    residual_utility_lower_bound_one_of_integralizable_deletions
      inst u x hunonneg hxfeas hxu hone hdelete hno_cert
  intro i
  have hle_i := hle_sub i
  have hge_i := hge_one i
  omega

end ABCVoting.Existence.CoreFewVoters
