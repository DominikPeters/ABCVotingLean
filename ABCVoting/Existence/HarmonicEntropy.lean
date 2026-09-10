import ABCVoting.Existence.HarmonicEntropy.CoreExistence
import ABCVoting.Existence.HarmonicEntropy.SortedLevels
import ABCVoting.Existence.HarmonicEntropy.Truncation

-- This repository uses MIT; Mathlib's header check requires an Apache header.
set_option linter.style.header false

/-!
# Core existence by harmonic entropy

`ABCInstance.exists_core` provides a committee of the prescribed size in the
ordinary core for every instance with a nonempty finite electorate. The proof
uses harmonic entropy, supported transportation, and a finite exchange argument.
The umbrella also exposes the sorted-prefix formula and finite truncation bounds.
-/
