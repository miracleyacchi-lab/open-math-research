# Exact replays

Run from this directory with Python 3 (assertions enabled), NumPy, Node.js and a C++17 compiler.

```sh
sha256sum -c SHA256SUMS
node seven-eight.js > regates.log
cmp seven-eight.log regates.log
python3 check-extra.py
python3 fivecore.py > refive.log
cmp fivecore.log refive.log
OPENBLAS_NUM_THREADS=1 python3 coverage.py seven.log eight.log > recov.log
cmp coverage.log recov.log
python3 linear_mixed.py > relinear.log
cmp linear_mixed.log relinear.log
```

The coverage script verifies exhaustion and the three raw-rank tests independently of the interval generator. Recompute all literal compressed witnesses by the commands in [BAND §4](BAND.md#4-replay-size-and-scope) and the remaining 36 by [EXTRA](EXTRA.md). The full BAND run is finite but longer than the scalar and auxiliary checks (its measured two single-core parts took 339 and 653 seconds before concurrency). No large-width theorem is inferred from those finite witness samples.
