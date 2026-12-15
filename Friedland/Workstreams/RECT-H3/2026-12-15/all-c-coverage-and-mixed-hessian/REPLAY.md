# Replay

Run from this package directory with Python 3, NumPy and Node.js. First check `sha256sum -c SHA256SUMS`. To avoid altering earlier evidence, copy the three old helpers into a disposable directory. The only change on the copied helper is exposing its existing rescue function.

```bash
set -eu
base=../bounded-gale-closure-and-extended-negative-routing
tmp=$(mktemp -d)
cp "$base"/{bounded-filter.js,bounded-rescue.js,last80.py} "$tmp/"
cp extra.js extra.py continued.js continued.py "$tmp/"
sed -i 's/module.exports={leftovers};/module.exports={leftovers,rescue};/' "$tmp/bounded-rescue.js"
node "$tmp/extra.js" > "$tmp/extra.json" 2> "$tmp/extra-count.log"
diff -u extra-count.log "$tmp/extra-count.log"
OPENBLAS_NUM_THREADS=1 python3 "$tmp/extra.py" < "$tmp/extra.json" > "$tmp/extra-rank.log"
diff -u extra-rank.log "$tmp/extra-rank.log"
node "$tmp/continued.js" 10 > "$tmp/continued.json" 2> "$tmp/continued-count.log"
diff -u continued-count.log "$tmp/continued-count.log"
python3 "$tmp/continued.py" 4 < "$tmp/continued.json" > "$tmp/continued.log"
diff -u <(sort continued-rank.log) <(sort "$tmp/continued.log")
diff -u corollaries.log <(python3 check-corollaries.py)
diff -u free-m.log <(node free-m.js)
diff -u residual.log <(python3 check-residual.py)
diff -u mixed-audit.log <(node mixed-audit.js)
```

The 112 rank tests use the fixed previous coefficient algorithm over the prime field 1009 and exact represented integer arithmetic. The sixth log column is the projected row count; the fifth and seventh are unknown-column count and rank. The 112 tests accepted all. Forty-three reused rows are taken from the previously verified eighty certificates; no reliance on numerical ranks. `extra-count.log` separately logs the finite filter and assignment counts.

`corollaries.log` is exact integer testing of proof gates at sample points only. `free-m.log` is exact integer allocation and matching only (two formats; 205,096 clusters), not a full original tangent rank or Lean evaluation. Infinite regimes follow from the paper proofs.

The second batch logs another 301 disjoint formats with full projected rank over the same prime field and seed. Its last column is the seed. The count log applies exactly to the command with argument 10. The analytic parts do not depend on the corollary samples or the sample audits of MIXED_HESSIAN and RESIDUAL.
