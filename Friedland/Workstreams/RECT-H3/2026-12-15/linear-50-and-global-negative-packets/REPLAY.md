# Verification and replay

From this package directory (2026-12-15), run:

```bash
set -eu
sha256sum -c SHA256SUMS
diff -u long-radial-audit.log <(node long-radial-audit.js)
diff -u linear-50-audit.log <(node linear-50-audit.js)
diff -u wide-free.log <(node wide-free.js)
diff -u zero-gate.log <(node zero-gate.js)
diff -u check-endpoints.log <(python3 check-endpoints.py)
tmp=$(mktemp -d)
cp ../bounded-gale-closure-and-extended-negative-routing/{bounded-filter.js,bounded-rescue.js} "$tmp/"
cp short-axis.js "$tmp/"
sed -i 's/module.exports={leftovers};/module.exports={leftovers,rescue};/' "$tmp/bounded-rescue.js"
diff -u short-axis.log <(node "$tmp/short-axis.js")
```

Long-radial: 2,285 exact scalar checks in 967 sample formats, not a tangent calculation. Wide-free: 5 strict examples beyond the old exception cap, 200 residual families sampled, 860 exact inequality samples, two intrinsic finite-field restriction matrices. Zero-gate: exhausts 24 base size triples (used in the proof by induction) and replays seven genuine strict formats with 1,005,439 source positions, 54,610 tiny lists and 51,153 zero-demand clusters. No original full tensor rank is inferred from these sample assignments or local matrix tests. The short-axis replay exhaustively enumerates its stated bounded interval, verifies existing gates, and validates 4,075 original and seven alternative integer allocations justified by the cited paper lemmas. This is a finite constructive certificate of that portion, distinct from the analytic tails.

LINEAR_50 adds 7,153 exact arithmetic checks in 1,552 sample formats, not a full tensor or Lean verification.
Paper proofs are the evidence for the infinite statements. No Lean, official submission or official acceptance.
