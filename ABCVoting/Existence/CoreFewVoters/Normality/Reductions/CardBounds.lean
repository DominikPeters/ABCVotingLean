import ABCVoting.Existence.CoreFewVoters.Normality.Reductions.Residual

open Finset BigOperators

namespace ABCVoting.Existence.CoreFewVoters

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

lemma residual_card_four_bounds
    (inst : ABCInstance V C k)
    (hk : 2 ≤ k)
    (hV : Fintype.card V = 4)
    (hcount_le_voters : availableTypeCount inst ≤ Fintype.card V)
    (hsize : ¬ availableTypeCount inst - 1 ≤ k) :
    k = 2 ∧ availableTypeCount inst = 4 := by
  have hgt : k + 1 < availableTypeCount inst := by
    omega
  constructor <;> omega

lemma residual_card_five_k_two_count
    (inst : ABCInstance V C k)
    (hk2 : k = 2)
    (hV : Fintype.card V = 5)
    (hcount_le_voters : availableTypeCount inst ≤ Fintype.card V)
    (hsize : ¬ availableTypeCount inst - 1 ≤ k) :
    availableTypeCount inst = 4 ∨ availableTypeCount inst = 5 := by
  have hgt : k + 1 < availableTypeCount inst := by
    omega
  omega

lemma residual_card_five_k_three_count
    (inst : ABCInstance V C k)
    (hk3 : k = 3)
    (hV : Fintype.card V = 5)
    (hcount_le_voters : availableTypeCount inst ≤ Fintype.card V)
    (hsize : ¬ availableTypeCount inst - 1 ≤ k) :
    availableTypeCount inst = 5 := by
  have hgt : k + 1 < availableTypeCount inst := by
    omega
  omega

end ABCVoting.Existence.CoreFewVoters
