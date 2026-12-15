# Exact replay and scope
Run from the package directory (Bash, Python 3 + NumPy, and Node.js):

```bash
set -eu
sha256sum -c SHA256SUMS
diff -u check-aspect.log <(python3 check-aspect.py)
diff -u nine-halves-audit.log <(node nine-halves-audit.js)
diff -u ten-audit.log <(node ten-audit.js)
diff -u original-path.log <(node original-path.js)
diff -u block-audit.log <(node block-audit.js)
diff -u fresh-axis.log <(node fresh-axis.js)
diff -u double_seed.log <(python3 double_seed.py)
tmp=$(mktemp -d)
cp ../bounded-gale-closure-and-extended-negative-routing/{bounded-rescue.js,bounded-filter.js} "$tmp/"
cp continued.{js,py} "$tmp/"
sed -i 's/module.exports={leftovers};/module.exports={leftovers,rescue};/' "$tmp/bounded-rescue.js"
node "$tmp/continued.js" 12 > "$tmp/continued.json" 2> "$tmp/count.log"
diff -u continued-count.log "$tmp/count.log"
python3 "$tmp/continued.py" 1 < "$tmp/continued.json" > "$tmp/rank.log"
diff -u <(sort continued-rank.log) <(sort "$tmp/rank.log")
```

The 558 projected matrices are tested over the prime field 1009, with 301 previously certified and 257 newly recorded. Root cross-checked all 558 result labels against the exact finite enumeration and independently reran 14 of the new ones (short-independent.log). Full replay may take several minutes. The nine-halves and aspect checks use exact arithmetic, not tangent matrices. The double-star seeds supply exactly four fixed minors used in an analytic induction.

The original path log is 18 perfect strict formats, all beyond the stated older carry gate. The enhanced replay tests their actual whole tangent quotient, 10 eligible primitive blocks, and 20 deliberately chosen rounded formats both by primitive block and whole path. All are exact nonzero normalized minors over 1009, lifted by the paper's genuine divided columns. The local- and whole-path ranks of one format are **not** counted as distinct formats. Do not combine the finite experiments into an all-parameter conclusion.

The fresh-axis replay uses the independent first-factor quotient, not the radial-first elimination. It checks 7 perfect-format ranks, including five small s=1 cases outside the previous path batch, and all 143,488 whole-owner cuts in those examples. Its abstract 5-cycle example has exact rank 9 rather than 10. These tests do not replace the owner-cut proof, or prove a generic perfect path in arbitrary dimensions.
