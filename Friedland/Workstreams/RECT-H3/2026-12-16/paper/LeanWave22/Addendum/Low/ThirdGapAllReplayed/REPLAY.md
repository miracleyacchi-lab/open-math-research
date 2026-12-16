# Four-row third long gap: unary tail and mixed receiver chart

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Compile the earlier chart, ManyGap, OffsetTwo and Wave21 ThirdGapExceptOne
prerequisites first; their source hashes and ordered import closures are
in DEPENDENCIES.json. From a clean packet directory:

```sh
set -eu
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
while IFS= read -r m; do
  lean -j1 -M3850 -DwarningAsError=true --root="$PWD" -o "$m.olean" "$m.lean"
done < ORDER
```

The unary extension cannot assign one extra label to each of m+2
independent slots. Its m purely dependent slots still have independent
charts. The two ordinary slots are put in one chart: the same extra
ordinary label is incident with both actual third-coordinate targets.
Weights are supported in their tested blocks, and the anchors have unit
weights. In that joint chart the old donors give exact Cauchy systems.
The left core pair at the chosen row is killed, while the right pair
retains one ambiguity coupling a single tail coordinate. The extra
ordinary label probes the sum of the two slots with independent first
and second equations. Those equations force the surviving right core
coordinate and both tails to vanish. Both ordinary blocks are then zero.
No independent-matrix or generalized-position inference is postulated:
the relevant matrix injectivity opens, frame kernel span, the H-chart
and the ordinary span are combined before transporting to the integer grid.

The checked terminal is RectangularH3.OneSided.Many.Unary.third_gap_all:
for each Nat b with Strict 4 b (b+5), it gives GridSpan at the expected rank.
There is no remaining parameter case in this strip. The general theorem
long_gap_offset_one gives the rank on arbitrary positive m with m+2 | b−1
and m(m+4)<2b+m+4, for b≥4. No claim about the entire H3 theorem is made.

Any included leanchecker replay logs replay only new declarations against
their known imports. They are not a fresh replay of the full dependency
closure or an official Left to Solve checker receipt.
