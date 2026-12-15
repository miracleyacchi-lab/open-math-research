# Exact replay

Use Python 3 with assertions enabled and NumPy for the true joint certificate matrices.

```sh
sha256sum -c SHA256SUMS
python3 balanced_hessian.py > /tmp/h3-balanced.log
cmp balanced_hessian.log /tmp/h3-balanced.log
OPENBLAS_NUM_THREADS=1 python3 third_gap.py > /tmp/h3-third-gate.log
cmp third_gap.log /tmp/h3-third-gate.log
OPENBLAS_NUM_THREADS=1 python3 third_gap_residual.py > /tmp/h3-third-ranks.log
cmp third_gap_residual.log /tmp/h3-third-ranks.log
```

The cutoff comparison has no sampled rank premise. The separate third-gap integer replay checks every required finite packet inequality before the eight exact rank matrices. The two papers and their replays have independent checks.
