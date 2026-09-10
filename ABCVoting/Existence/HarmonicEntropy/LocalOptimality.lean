import ABCVoting.Existence.HarmonicEntropy.Canonical
import ABCVoting.Existence.HarmonicEntropy.Addition
import ABCVoting.Existence.HarmonicEntropy.Deletion
import ABCVoting.Existence.HarmonicEntropy.LocalExchange
import ABCVoting.Existence.HarmonicEntropy.CoreCertificate

/-!
# Local harmonic entropy maxima satisfy the core

The quantitative exchange threshold is q - n/(k+1). All conclusions use the
existing Hare-core predicate; q remains a parameter of the payment objective.
-/

open Finset BigOperators
namespace ABCVoting.HarmonicEntropy
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] {k : ℕ}

/-- No replacement of an elected candidate by an unelected one improves the objective. -/
def IsLocalMaximum (inst : ABCInstance V C k) (W : Finset C) (q : ℝ) : Prop :=
  ∀ c ∈ W, ∀ d ∉ W, committeeValue inst (insert d (W.erase c)) q ≤ committeeValue inst W q

lemma isLocalMaximum_of_maximum (inst : ABCInstance V C k) (W : Finset C) {q : ℝ}
    (hW : W.card = k)
    (hmax : ∀ T : Finset C, T.card = k → committeeValue inst T q ≤ committeeValue inst W q) :
    IsLocalMaximum inst W q := by
  intro c hc d hd
  apply hmax
  have hd' : d ∉ W.erase c := fun h => hd (mem_erase.mp h).2
  rw [card_insert_of_notMem hd', card_erase_of_mem hc, hW]
  exact Nat.sub_add_cancel inst.k_pos

/-- The paper's quantitative local criterion, specialized in its conclusion
to the repository's standard Hare core. -/
theorem is_in_core_of_small_exchanges [Nonempty V] (inst : ABCInstance V C k)
    (W : Finset C) (hW : W.card = k) {q : ℝ}
    (hlo : (Fintype.card V : ℝ) / (k + 1) < q)
    (hhi : q ≤ (Fintype.card V : ℝ) / k)
    (hlocal : ∀ c ∈ W, ∀ d ∉ W,
      committeeValue inst (insert d (W.erase c)) q - committeeValue inst W q <
        q - (Fintype.card V : ℝ) / (k + 1)) :
    inst.is_in_core W := by
  have hq : 0 < q := lt_of_le_of_lt (by positivity) hlo
  obtain ⟨x, hx, hopt, hcanonical, _⟩ := exists_canonical_optimal inst W hq.le
  have hdel : ∀ S : Finset C, S.card = k + 1 →
      ∃ c ∈ S, committeeValue inst S q - committeeValue inst (S.erase c) q ≤
        (Fintype.card V : ℝ) / (k + 1) := by
    intro S hS
    have hcapacity : (Fintype.card V : ℝ) < (S.card : ℝ) * q := by
      have hh := (div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)).mp hlo
      simpa only [hS, Nat.cast_add, Nat.cast_one, mul_comm] using hh
    simpa only [hS, Nat.cast_add, Nat.cast_one] using
      committeeValue_deletion_le_average inst S hq hcapacity
  have hres := ABCVoting.FiniteExchange.unselected_lt_of_local_exchange
    (fun T => committeeValue inst T q) W hW (fun c => ∑ i ∈ inst.supporters c, x i none)
    q ((Fintype.card V : ℝ) / (k + 1)) hlo hlocal
    (fun d hd hload => committeeValue_addition_bound inst W hq hx hopt hcanonical d hd hload) hdel
  have hcert : inst.ReserveCertificate W q (fun i => x i none) (fun i c => x i (some c)) := {
    reserve_nonneg := fun i => hx.nonneg i none
    payment_nonneg := fun i c => hx.nonneg i (some c)
    payment_eq_zero := hx.2.1
    budget := fun i => by simpa only [Fintype.sum_option] using (hx.1 i).2
    payment_le_reserve := fun i c _ _ => hcanonical i c
    selected_capacity := fun c _ => hx.2.2 c
    unselected_capacity := fun c hc => (hres c hc).le }
  exact inst.is_in_core_of_reserve_certificate_of_strict_reserves W q _ _ hcert hhi hres

/-- Every local maximum at an admissible internal payment capacity lies in the Hare core. -/
theorem is_in_core_of_local_maximum [Nonempty V] (inst : ABCInstance V C k)
    (W : Finset C) (hW : W.card = k) {q : ℝ}
    (hlo : (Fintype.card V : ℝ) / (k + 1) < q)
    (hhi : q ≤ (Fintype.card V : ℝ) / k) (hlocal : IsLocalMaximum inst W q) :
    inst.is_in_core W := by
  apply is_in_core_of_small_exchanges inst W hW hlo hhi
  intro c hc d hd
  have hm := hlocal c hc d hd
  linarith

/-- Every globally maximizing committee lies in the Hare core. -/
theorem is_in_core_of_maximum [Nonempty V] (inst : ABCInstance V C k)
    (W : Finset C) (hW : W.card = k) {q : ℝ}
    (hlo : (Fintype.card V : ℝ) / (k + 1) < q)
    (hhi : q ≤ (Fintype.card V : ℝ) / k)
    (hmax : ∀ T : Finset C, T.card = k → committeeValue inst T q ≤ committeeValue inst W q) :
    inst.is_in_core W :=
  is_in_core_of_local_maximum inst W hW hlo hhi (isLocalMaximum_of_maximum inst W hW hmax)

end ABCVoting.HarmonicEntropy
