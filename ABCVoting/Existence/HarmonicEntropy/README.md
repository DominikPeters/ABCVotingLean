# Harmonic entropy and core existence

This development follows the harmonic-entropy construction in Patrick Becker,
Matthias Greger, and Dominik Peters, *Existence of the Core in Approval-Based
Committee Elections*, September 2026.
Import `ABCVoting.Existence.Core` for the result and its supporting development.

The main public declarations are:

- `ABCInstance.HarmonicEntropy`: the irresolute voting rule selecting **all**
  size-`k` committees maximizing optimized harmonic entropy, with the Hare
  payment capacity `n/k`.
- `ABCInstance.HarmonicEntropy_isWellFormed`: the rule returns at least one
  committee and every returned committee has size `k`.
- `ABCInstance.HarmonicEntropy_is_in_core`: every returned committee satisfies
  the existing ordinary-core predicate.
- `ABCInstance.exists_core`: a committee of size `k` in the core exists for
  every finite instance with a nonempty electorate.

The instance already assumes `0 < k` and `k ≤ Fintype.card C`. Fairness
statements use the repository's existing Hare-quota axioms. The parameter
`q` remains explicit in payment feasibility, the objective, and exchange
bounds; it does not change the axiom architecture. Core+, quota-dependent
fairness axioms, and the strict Droop endpoint remain deferred.

## Correspondence with the paper

The numbers below refer to the compiled September 2026 manuscript.

| Paper object or result | Lean declaration(s) |
| --- | --- |
| Water levels `f_l`: Section 4.1 and Proposition 4.1 | `level`, `excess_level`, `level_eq_of_excess_eq`, `level_le_iff` |
| Sorted prefix masses `S_t`: Section 4.1 | `largestMass`, `level_eq_largestPrefixMaximum`, `exists_largestPrefix_attaining_level` |
| Shift operator `Phi`: Lemma 4.2 | `fill`, `level_fill`, `sum_fill`, `fill_some_le` |
| Harmonic entropy `F`: Definition 4.3 | `harmonicEntropy`, `entropyTerm` |
| Continuity, concavity, symmetry, and zero-padding: Lemma 4.4 | `continuousOn_harmonicEntropy`, `concaveOn_harmonicEntropy`, `harmonicEntropy_equiv`, `harmonicEntropy_zeroExtend` |
| Entropy at a point mass and the uniform distribution: Section 4.2 | `harmonicEntropy_pointMass`, `harmonicEntropy_uniformVector`, `harmonicEntropy_le_uniformVector` |
| Exact entropy increase: Proposition 4.5 | `harmonicEntropy_fill_sub_of_max` |
| Payment systems and objective `V(W)`: Definitions 3.2 and 5.1 | `Feasible`, `allocationEntropy`, `committeeValue`, `committeeValue_eq_of_optimal` |
| Canonical payments: Lemma 5.2, (O1)--(O3) | `exists_optimal_payment_system`, `reserve_lower_bound` |
| Addition bound: Lemma 5.3 | `committeeValue_addition_bound` |
| Capacity surplus `Gamma`: proof of Lemma 5.4 | `Auxiliary.capacitySurplus`, `Auxiliary.capacitySurplus_eq_neg_defect` |
| Deletion bound: Lemma 5.4 | `committeeValue_deletion_le_average` |
| Quantitative local criterion: Lemma 6.2 | `is_in_core_of_small_exchanges` (ordinary Hare-core conclusion) |
| Global and local maxima: Lemma 6.2 and proof of Theorem 6.1 | `is_in_core_of_maximum`, `is_in_core_of_local_maximum` |
| Core existence: Theorem 6.1 | `HarmonicEntropy_is_in_core`, `exists_core` (ordinary Hare-core specialization) |
| Truncation `F_T` and `V_T`: Section 7 | `truncatedEntropy`, `truncatedCommitteeValue` |
| Tail estimate and committee error: proof of Lemma 4.4 and equation (10) | `truncatedEntropy_error`, `committeeValue_truncation_error_of_card` |

The paper's core+ characterization, LP implementation, and polynomial-time
algorithm are not formalized here. The truncation bounds and quantitative
exchange criterion provide their mathematical ingredients; the voting rule
itself is currently a noncomputable argmax definition.

## Proof organization

- `WaterLevel`, `SortedLevels`: subset maxima, their equivalence to sorted
  prefix maxima, excess-mass characterization, and exact water-level shift.
- `Entropy`, `Regularity`, `Symmetry`, `EntropyBounds`: convergence,
  continuity, concavity, symmetry, uniform maximality, and sharp series tails.
- `FillAt`, `DeleteRow`: fixed-coordinate filling and its exact inverse.
- `Payments`, `Canonical`: compact feasible allocations, maximizing entropy,
  and minimizing squared payments among its maximizers.
- `Transportation`, `Auxiliary`, `QuadraticTransport`: supported reserve
  redistribution, quantitative capacity surplus, and quadratic balancing.
- `Addition`, `Deletion`: addition gains at least `q` and deletion loss at
  most `n / W.card`. The old strict loss bound below `q` is a corollary.
- `FiniteExchange`, `LocalExchange`, `LocalOptimality`: finite maximization
  and the quantitative replacement threshold `q - n/(k+1)`.
- `CoreCertificate`: ordinary-core membership from reserves and payments.
- `Truncation`: active-coordinate error estimates and attained truncated
  committee optima, with error at most `n*k/(T+1)` on size-`k` committees.
- `Rules/HarmonicEntropy/Defs`, `Rules/HarmonicEntropy/Core`: the voting rule,
  nonemptiness, and the core guarantee for every winner.
- `CoreExistence`: the public existence theorem, obtained from the rule.

## Representation choices

Vectors are functions on arbitrary finite types. The base `level` definition
maximizes over all subsets, including the empty subset with ratio zero.
`SortedLevels` proves exact agreement with the paper's positive-length sorted
prefix maximum on nonnegative vectors with a nonempty coordinate type.

`fill v` uses `Option ι`: `none` is the new coordinate and `some i` is an
old coordinate. Election allocations instead use a fixed `Option C`:
`none` is the reserve, and payments outside the approved elected candidates
are zero. Zero-padding and embedding invariance relate these vectors to the
paper's variable-length rows. Truncation bounds explicitly restrict to active
coordinates, giving dependence on `k` rather than all `m` candidates.

Auxiliary transportation uses actual payments and minimizes their squared sum,
as in the current paper. The older `defect` quantity is the negative of the
paper's `capacitySurplus`. Its full quantitative bound is retained when
selecting the subset and the candidate to remove.

The transportation cut includes every source whose entire allowed neighborhood
lies in the destination set. In particular, its empty cut forces sources with
no allowed destination to have zero supply.

All proofs use Lean's standard axioms; none is admitted.
