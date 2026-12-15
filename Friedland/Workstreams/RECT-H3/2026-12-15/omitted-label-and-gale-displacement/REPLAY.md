# Replay and verification limits

```bash
set -eu
sha256sum -c SHA256SUMS
diff -u check-displacement.log <(python3 check-displacement.py)
diff -u check-contact.log <(python3 check-contact.py)
diff -u check-uniform.log <(python3 check-uniform.py)
diff -u odd-four.log <(OPENBLAS_NUM_THREADS=1 python3 odd-four.py)
diff -u cyclic-even.log <(OPENBLAS_NUM_THREADS=1 python3 cyclic-even.py)
diff -u even-lower.log <(OPENBLAS_NUM_THREADS=1 python3 even-lower.py)
```

Requires Python 3 and NumPy for the last three commands. All outputs were independently reproduced. The odd regression includes 3,200 exact imbalanced arithmetic cases and 56 genuine paired first-order matrix systems over the prime field 1009. The cyclic regression covers 50,347 integer routings and 12 genuine first-order systems; the lower-side replay checks 56 actual projected rank systems. Finite rank logs are not the reason for the infinite statements. The new Gale tests are proved by geometric incidence and rank arguments; the two extra scripts only reproduce exact integer comparisons, including 10,000 cases of the thin-contact family and the independently proved zero-block bound arithmetic. No Lean run.
