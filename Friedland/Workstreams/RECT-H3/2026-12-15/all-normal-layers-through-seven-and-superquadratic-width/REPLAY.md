# Replay and interpretation

From this directory, run `sha256sum -c SHA256SUMS`. Exact actual-factor checks:

```
node small-d2.js | diff -u small-d2.log -
node small-d3.js | diff -u small-d3.log -
node small-d456.js | diff -u small-d456.log -
node small-d7.js | diff -u small-d7.log -
python3 -B width-arithmetic.py | diff -u width-arithmetic.log -
```

The four Node programs form the finite part of the small-layer proofs.
They reconstruct integer factors from their signed-free 32-bit xorshift
seeds and use exact GF(1009) ranks. A (d=7) record gives an upper
(c) witness and a lower endpoint `cMin`. Every intermediate (c)
is proved by projection at the same (r), not individually sampled.
The Python log is arithmetic only for the independent unbounded
width theorems; it is not a witness of tangent rank for those ranges.
