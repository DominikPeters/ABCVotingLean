import ABCVoting.Existence.HarmonicEntropy.FiniteExchange
import Mathlib.Tactic.Linarith

/-!
# Quantitative candidate exchanges

An addition gain and a uniform deletion bound force strict reserve-load bounds
whenever all single-candidate replacements have sufficiently small gains.
-/

open Finset
namespace ABCVoting.FiniteExchange
variable {C : Type*} [DecidableEq C]

/-- A quantitative local exchange bound forces all unelected reserve loads below q. -/
theorem unselected_lt_of_local_exchange {k : ℕ} (value : Finset C → ℝ)
    (W : Finset C) (hW : W.card = k) (R : C → ℝ) (q b : ℝ) (hgap : b < q)
    (hlocal : ∀ c ∈ W, ∀ d ∉ W,
      value (insert d (W.erase c)) - value W < q - b)
    (hadd : ∀ d ∉ W, q ≤ R d → value W + q ≤ value (insert d W))
    (hdel : ∀ S : Finset C, S.card = k + 1 →
      ∃ c ∈ S, value S - value (S.erase c) ≤ b) :
    ∀ d ∉ W, R d < q := by
  intro d hd
  by_contra hnot
  have ha := hadd d hd (le_of_not_gt hnot)
  obtain ⟨c, hc, hloss⟩ := hdel (insert d W) (by simp [hd, hW])
  have hgain : q - b ≤ value ((insert d W).erase c) - value W := by linarith
  have hcd : c ≠ d := by
    intro he
    subst c
    simp [hd] at hgain
    linarith
  have hcW : c ∈ W := (mem_insert.mp hc).resolve_left hcd
  have heq : (insert d W).erase c = insert d (W.erase c) := by
    ext a
    simp only [mem_erase, mem_insert]
    aesop
  rw [heq] at hgain
  exact (not_lt_of_ge hgain) (hlocal c hcW d hd)

end ABCVoting.FiniteExchange
