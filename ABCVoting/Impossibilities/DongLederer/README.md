# DongLederer Formalization

This folder develops the Dong-Lederer characterization proof for approval-based
committee rules in Lean.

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
- `NatScaling.lean`: Alternative duplication/sum construction using `Sum`-tagging
  and relabeling back to `ℕ`, plus the induced vector-scaling lemma.
- `Domain.lean`: Ballot space for a fixed candidate set, construction of profiles
  from ballot-count vectors, and setup for extending rules to vector domains
  (including permutation lemmas and neutrality for the `gHat` extension).
- `Hyperplane.lean`: Winner regions with fixed candidate set and `gHat`-based
  regions, their real closures, and separation of points from closed cones.
  Adds the ballot-space submodule and the open-open separation setup for
  hyperplane arguments (`winnerRegionRealHatC_sub_*`,
  `winnerRegionRealHatC_sub_separating`), plus rational-density scaffolding
  in the ballot submodule (`ratCoord`/`realCoord`, `ratBallotSet`/`realBallotSet`,
  `closure_ratBallotSet`, `exists_ratVector_of_mem_ratBallotSet`,
  `exists_ratBallot_in_open_submodule`) and coverage/nonemptiness lemmas
  (`ratBallotSet_subset_union_realHatC`, `realBallotSet_subset_union_realHatC`,
  `winnerRegionRealHatC_sub_union_univ`, `exists_winnerRegionRealHatC_sub_nonempty_interior`
  with a `BaireSpace` assumption).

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
  (`gHat_neutral`).
- Hyperplane prelude (closed winner regions + separation of point from closed
  cone): formalized in `Hyperplane.lean` (`winnerConeC`, `winnerRegionRealC`,
  `winnerRegionRealC_sep_point`) and the `gHat`-based analogs
  (`winnerRegionHatC`, `winnerRegionRealHatC`, `winnerRegionRealHatC_sep_point`,
  `winnerRegionHatC_neutral`).
- Hyperplane argument setup in the ballot-space submodule: `ballotSubmodule`,
  `winnerRegionRealHatC_sub_*` (closed/convex/cone/interior scaling) and the
  open-open separation lemma `winnerRegionRealHatC_sub_separating` (still
  requires disjoint/nonempty interiors), plus rational-density and coverage
  lemmas for the ballot submodule (see above).

Not yet formalized: full Lemma `domain` statement, hyperplane lemmas
`jointHyperplane`/`jointPolyhedron`/`jointEasySymmetry`/`hyperplanes` (in
particular, the disjointness/nonemptiness of interiors and symmetry arguments,
including removing the provisional `BaireSpace` assumption and propagating
nonempty interiors to all committees),
Lemma `s1`, and subsequent Thiele/BSWAV proof steps.
