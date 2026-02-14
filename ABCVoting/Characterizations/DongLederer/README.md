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
- `Convexity.lean`: Canonical duplication/sum helpers in the type-level
  electorate model.
- `QConvexity.lean`: ℚ/ℝ convexity bridge (`closure` of ℚ-convex set is ℝ-convex).
- `Domain.lean`: Ballot space for a fixed candidate set, construction of profiles
  from ballot-count vectors, and the representation-explicit `RatRep`/`gHat`
  core. Uses a fixed-candidate-set ballot-count invariance hypothesis
  `Rule.BallotCountInvariant f cand`.
- `DomainExtension.lean`: Paper-facing extension layer over `Domain.lean`:
  `gNatExt`/`gIntExt`/`gRatExt`, representation-independence lemmas, and
  compatibility/transport lemmas used by the hyperplane development.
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
  `jointHyperplane`/`jointPolyhedron` (antisymmetrization + averaging of
  separators, nonzero witnesses, and lifted-permutation equivariance), together
  with the resulting polyhedral characterization wrappers.

## Paper mapping (current progress)

- Vector/profile encoding prelude (appendix intro before Lemma `domain`):
  formalized in `Vectors.lean`, `Profiles.lean`, `Convexity.lean`.
- Lemma `domain`, Step 1 (extension to `ℤ`, well-definedness via adding full
  ballot profile): formalized via the core in `Domain.lean` plus the
  representation-explicit extension lemmas in `DomainExtension.lean`.
- Lemma `domain`, Step 2 (extension to `ℚ`, well-definedness via scaling):
  formalized via the core in `Domain.lean` plus `DomainExtension.lean`
  (`gRatExt_natScale`, `gRatExt_eq_of_rep_full`, and related bridges).
- `Domain.lean` provides the support predicate `IsBallotVector`, the
  representation core (`RatRep`, `gRat`, `gHat`), profile compatibility
  (`gHat_profileVectorRat`), and neutrality transport (`gHat_neutral`).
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
- Hyperplane symmetry/averaging step (`hyperplanes`, claims (2) and (3) style
  structure): formalized in `SymmetricHyperplanes.lean` via averaged separators
  with nonzero witnesses, antisymmetry, and lifted-permutation equivariance
  (`hyperplanes_averaged_sep_antisym`, `hyperplanes_with_lift_equivariance`).

Not yet formalized: Lemma `s1` and subsequent Thiele/BSWAV proof steps.

Current design choice: keep `Rule.BallotCountInvariant f cand` explicit for the
fixed-candidate extension layer.
