# One checked degree and a reproducible source generator

This package is deliberately separate from early59C and reduced31.
The only new Lean result claimed here is the checked degree-zero
proposition D18_20_26h0_ok in RectangularH3.OrbitFixed28.Five.
It checks all 520 rows of the full mixed-anchor block over GF(5)
with 8 free prototypes, 7 fixed anchors and cyclic order 18.
No other degree follows from this one. It is not the grid theorem.

On Lean 4.33.1 use the dependencies of Early31Reduced on LEAN_PATH, plus
OrbitQuinaryTree28 and KernelBool. Standard-axiom audit is in the log.

    sha256sum -c SHA256SUMS
    lean -j1 -M4600 -DwarningAsError=true --root=. -o EarlyFive18_20_26W31B0.olean EarlyFive18_20_26W31B0.lean

For byte-for-byte regeneration, install NumPy, put the unpacked seeds
from early59C in a sibling folder, then use a scratch directory:

    mkdir -p emit
    (cd emit; f=$(echo ../../early59C/seeds/18-20-26-*.in)
      python3 ../early31_five.py "$f" "${f%.in}.log" 0 1)
    cmp EarlyFive18_20_26W31B0.lean emit/EarlyFive18_20_26W31B0.lean

The generator's optional bounds are first degree (inclusive) and end
degree (exclusive). B0 defines the layout and must be compiled before
other degrees. The generated terminal is a draft unless all degrees and
the terminal have independently passed Lean. Terminals use Early31ReducedSound,
MatchingCovers and Mathlib.Tactic.FinCases. The finite-field inverse data
are not trusted by the proof: redAccepted is required for every degree.
