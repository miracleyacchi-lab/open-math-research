# Single-file check of the rectangular H2 implication

Official child `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2`. The upstream reduction at blob `e14cfa345c4ce68b585750a8d302e50e45d18b4e` gives the same proposition as `RectH2.H2Exact` by reflexivity in Lean. In particular the witnesses precede the universal tensor, the ceiling has denominator b+c+1, and the finite grid has 6bc+1 elements.

## What is proved

The final declaration `DenseSupportWitness.exact_of_remaining_gates` still needs both of the following.

1. The outside-strip cases with 5 ≤ b, b+1 < c < 2(b−1), excluding DirectSimpleCase and the strip 26b < 15r and 4r < 7b, need a ComplexWitness. The source is the original shared-pole paper f1228468, §§2–5.
2. For every NarrowChart with 0 < D < B and the other Unbalanced inequalities, the original partial tangent Witness is required. See the unbalanced-chain paper, §§3–5. The arithmetic conditions alone cannot discharge this premise.

These are hypotheses in a verified implication. The file contains no unconditional official solution. The last parsing repair qualifies LocalParameters.slack so the inequality cannot be parsed as a graph relation.

## Construction and verification

The retained dependency closure comprises 69 files. Three consecutive builds use the original import order within sections. They contain 42, 11 and 16 files respectively. Lean 4.33.1 with autoImplicit false and warningAsError accepted all three. Independent leanchecker replay succeeded for every group. All 507 nonempty printed axiom reports use only propext, Classical.choice and Quot.sound.

Trace.lean walks the kernel declarations reachable from the final implication, including proofs. It runs only on the build side. The manifest records original file hashes and omitted source intervals. The generator checks the hashes, removes diagnostics and comments and expands local notation. Any changed source requires a fresh trace and recheck. The compact body is 479,798 bytes, SHA-256 `f6da309cc49ca712c94b3a417a8b39825f975bf2232097d72e4dc83a36384f8e`. The body alone has 44,490 bytes of headroom under the 524,288-byte default. Adding further proof terms will change this budget.

The compact body passed restricted code lint with upstream tools/lint.py blob 81bb61a924ccbea177e842c4ae584d8aaab45237. It also passed a new strict Lean build (135.2 seconds) and standalone kernel replay (133.3 seconds). These are local results, separate from the official target and full submission checks.

## Reproduction

Start at this checkout root with the pinned Lake dependencies. Use a fresh output directory. The optional final command regenerates and compares the slices. The separate audit file is for local inspection only.

```bash
set -eu
root="$PWD"
work="$(mktemp -d)"
python3 scripts/friedland_compact_body.py rect "$work/MiniRect.lean"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
leanbin="$(lake env which lean)"
checker="$(lake env which leanchecker)"
(
  cd "$work"
  "$leanbin" -j2 -DwarningAsError=true -o MiniRect.olean MiniRect.lean
  "$checker" MiniRect
  printf '%s\n' 'import MiniRect' '#print axioms ResearchVerification.Friedland.RectH2.DenseSupportWitness.exact_of_remaining_gates' > Audit.lean
  "$leanbin" -DwarningAsError=true Audit.lean
)
lake env python3 "$root/Friedland/Workstreams/RECT-H2/2026-12-13/conditional-single-file/retrace.py" "$work/trace"
```

The standalone audit on the compact body reported only propext, Classical.choice and Quot.sound for the implication. Focused run 49096703390 passed all seven modules from AdjacentSeeds through AlignedSingleProduct individually, and stopped on the same slack parsing issue at line 331 of DenseSupportWitness. The focus now isolates that module.
