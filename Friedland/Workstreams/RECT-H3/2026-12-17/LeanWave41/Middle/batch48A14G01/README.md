# Literal split-board witnesses: batch A14G01

These 638 individually decoded rank plateaux cover 2196 triples (a,b,c)
according to the separate interval tally. The Lean proof reduces the
actual chart conditions in blocks of at most 64 packed rows, joins
their results, then uses Middle48.project at the official grid.
A lookup is certified, not a claim that its domain is the entire wing.
The input words in this source suffice; no external binary file or
generator is needed to replay this module. Imports Early48Compact.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early48BatchA14G01.olean Early48BatchA14G01.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
