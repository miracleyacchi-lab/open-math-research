# Actual 13-row carrier: two-seam expansion followed by global GridSpan
Module: WideForestThirteen39.lean. Namespace RectangularH3.Wide29.Forest39.Flow.

- line13: for every q ≥ 32, Scaled 13 q (2q+1) 1 (q−11). The independent entrance certificates at q=28,29 are consumed directly, not supplied as assumptions.
- unit13: Strict 13 b c, b ≥ 27, E=2(b+11)+1 imply GridSpan 13 b c (expected 13 b c). The two boundary widths 27,28 use four exact packets.
- band13: Strict 13 b c, b ≥ 6292 and E=2(b+11)+δ for 1 ≤ δ ≤ 22 imply the same integer-grid conclusion. No chart, parity, rank or divisibility input.

Imports: WideForestFlowStep39 (compiled39-flow-step), WideForestMany39 (compiled39-forest-many), EchoForestRedeem39, EchoForestPrime39, EchoForestTerminal39, WideForestA13J2Q2839 and WideForestA13J2Q2939 (compiled39-flow-13; EchoForestBundle40).
Verification log: many39t.batch, exit 0, peak 2,310,524 KiB, 50.84 s elapsed. All three declarations use only propext, Classical.choice, Quot.sound. General 13-row H3 outside these stated assumptions remains separate.
Verification: Lean 4.33.1 compiler with warnings treated as errors; see individual logs including the declarations' axiom reports. These are compiler passes, not fresh-import kernel replay or Left to Solve acceptance. No claim beyond the stated hypotheses.
