# DongLederer Formalization

This folder develops the Dong-Lederer characterization proof for approval-based
committee rules in Lean.

## Original paper

The original paper we are formalizing is available at `papers/thiele-characterization.tex` in the root of the project. This should be read in relevant parts to understand the formalization.

## Files

- `Profiles.lean`: Core profile structure (voters, candidates, ballots), disjoint
  sum of profiles, and voter/candidate permutations.
- `Axioms.lean`: Definitions of rules, committees, well-formedness/non-imposing,
  and the axioms used in the characterization (anonymity, neutrality, consistency,
  weak efficiency, independence of losers, choice set convexity).
- `Vectors.lean`: Profile-to-vector encoding via ballot counts; operations on
  profiles (duplication, sums) and vector-level lemmas under permutations.
- `Regions.lean`: Winner-region definition in vector space and basic closure
  properties induced by axioms (consistency/anonymity/neutrality).
- `Disjointify.lean`: Construction of a disjoint copy of a profile on `ℕ` via
  fresh voter IDs and a permutation.
- `Convexity.lean`: Disjoint-sum and duplication lemmas specialized to `ℕ`,
  showing additive/scaling closure of winner regions.
- `QConvexity.lean`: ℚ/ℝ convexity bridge (`closure` of ℚ-convex set is ℝ-convex).
- `NatScaling.lean`: Alternative duplication/sum construction using `Sum`-tagging
  and relabeling back to `ℕ`, plus the induced vector-scaling lemma.
- `Domain.lean`: Ballot space for a fixed candidate set, construction of profiles
  from ballot-count vectors, and setup for extending rules to vector domains
  (including permutation lemmas and neutrality for the `gHat` extension). Uses a
  fixed-candidate-set ballot-count invariance hypothesis `Rule.BallotCountInvariant f cand`.
- `RationalCone.lean`: Rational/real feasibility transfer via Farkas, giving
  rational nonnegative witnesses whenever real ones exist.
- `HyperplaneInfrastructure.lean`: Winner regions with fixed candidate set and
  `gHat`-based regions, their real closures, rational-density scaffolding in the
  ballot submodule (`ratCoord`/`realCoord`, `ratBallotSet`/`realBallotSet`,
  `closure_ratBallotSet`, `exists_ratVector_of_mem_ratBallotSet`,
  `exists_ratBallot_in_open_submodule`) and coverage/nonemptiness lemmas
  (`ratBallotSet_subset_union_realHatC`, `realBallotSet_subset_union_realHatC`,
  `winnerRegionRealHatC_sub_union_univ`, `exists_winnerRegionRealHatC_sub_nonempty_interior`).
- `HyperplaneSeparation.lean`: Ballot-space submodule, closed/convex/interior
  scaling lemmas (`winnerRegionRealHatC_sub_*`), open-open separation setup
  (`winnerRegionRealHatC_sub_separating_of_nonimposing`), and the first hyperplane
  lemmas (`jointHyperplane`, `jointPolyhedron`, `jointEasySymmetry`).
- `Hyperplane.lean`: Convenience re-export of the infrastructure + separation
  files.
- `SymmetricHyperplanes.lean`: Symmetrized hyperplane construction on top of
  `jointHyperplane`/`jointPolyhedron` (antisymmetrization of separators and the
  resulting polyhedral characterization). The permutation-equivariance clause
  of the paper lemma is still pending.

## Paper mapping (current progress)

- Vector/profile encoding prelude (appendix intro before Lemma `domain`):
  formalized in `Vectors.lean`, `Profiles.lean`, `Disjointify.lean`,
  `Convexity.lean`, `Regions.lean`.
- Lemma `domain`, Step 1 (extension to `ℤ`, well-definedness via adding full
  ballot profile): formalized in `Domain.lean` (`IntRep`, `gInt`,
  `gNat_addBallotOnes`, `gInt_eq_of_rep_full`, `fullBallotProfile_winners`).
- Lemma `domain`, Step 2 (extension to `ℚ`, well-definedness via scaling):
  formalized in `Domain.lean` (`RatRep`, `gRat`, `gNat_natScale`,
  `gInt_natScale`, `gRat_eq_of_rep_full`).
- `Domain.lean` now also includes: support predicate `IsBallotVector`,
  existence lemmas for `IntRep`/`RatRep`, and a canonical extension `gHat`
  with profile-compatibility (`gHat_profileVectorRat`) and neutrality
  (`gHat_neutral`). `gHat_neutral` assumes ballot-count invariance for `cand`
  and uses `Rule.BallotCountInvariant.image` to derive it for `cand.image τ`
  under neutrality.
- Hyperplane prelude (closed winner regions + separation of points from closed
  convex sets): formalized in `HyperplaneInfrastructure.lean` (`winnerRegionRealHatC`,
  `winnerRegionRealHatC_sep_point`, `winnerRegionHatC_neutral`).
- Rational feasibility bridge (real witnesses imply rational witnesses):
  formalized in `RationalCone.lean` and used in `HyperplaneInfrastructure.lean` for convex-hull
  coefficient transfer.
- Hyperplane argument setup in the ballot-space submodule: `ballotSubmodule`,
  `winnerRegionRealHatC_sub_*` (closed/convex/interior scaling) and the separation
  glue lemma `winnerRegionRealHatC_sub_separating_of_nonimposing` (derives a
  separating functional directly from the axioms/non-imposing hypotheses), plus
  rational-density and coverage lemmas for the ballot submodule (see above).

Not yet formalized: the permutation-equivariance clause (item (3)) of the
hyperplane lemma `hyperplanes` (symmetry/averaging construction). Lemma `s1`
and subsequent Thiele/BSWAV proof steps also remain.

Open design point (BCI vs. anonymity): `Profile` uses a total function
`approves : V → Finset C`, but the axioms only constrain it on voters
`v ∈ P.voters`; off‑voter approvals are unconstrained. The vector
`profileVectorRat` only counts ballots of actual voters, so it forgets the
off‑voter part. By contrast, `Rule.Anonymous` (via `permuteVoters`) permutes the
entire `approves` function. Hence two profiles can have identical ballot counts
on voters but still differ off‑voter, and need not be related by a permutation.
So anonymity alone does not yield ballot‑count invariance. Current approach:
keep `Rule.BallotCountInvariant f cand` as an explicit assumption. Alternative:
add a “voter‑extensionality” axiom (rules ignore off‑voter approvals) or refactor
`Profile` so approvals are only defined on voters.
