# Vendored Duality Library

This directory vendors the Lean sources from the Duality project:

- Upstream: <https://github.com/madvorak/duality>
- Base commit: `b0787cb7a97bc7bc27e230e7dc1f06a62608ced7`
- Local package target: `[[lean_lib]] name = "Duality"` in `lakefile.toml`

The ABCVoting development currently imports `Duality.FarkasBasic` for `equalityFarkas`
in `ABCVoting/Characterizations/DongLederer/RationalCone.lean`.

These files include local compatibility edits for the repository's Lean toolchain
(`leanprover/lean4:v4.27.0-rc1`). Do not replace this directory with an upstream
Lake dependency unless those compatibility edits have first been pushed to a fork
or upstream and the dependency is pinned to that commit.

The sibling directory `duality-git/`, if present, is only a scratch checkout used
to compare with upstream. It is ignored by git and is not part of the Lake package.
