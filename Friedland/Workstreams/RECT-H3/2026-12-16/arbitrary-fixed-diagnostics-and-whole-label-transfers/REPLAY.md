# Replay
Dependencies: Python 3, NumPy. GF(1009) exact integer reductions; no tolerance tests.
- OPENBLAS_NUM_THREADS=1 python check.py > check.log : 210 graded and arbitrary non-graded fixed diagnostic profiles; exact at constructed collisions, then lower bound at original non-graded auxiliaries via nonzero third torus scales.
- OPENBLAS_NUM_THREADS=1 python block_transfer.py > block_transfer.log : 90 distinct-slope whole-label tests (40 empty-recipient, 57 multiple-donor).
- OPENBLAS_NUM_THREADS=1 python subset.py > subset.log : 80 tests with arbitrary evaluation subsets of M source labels; includes ell>M and zero evaluations.
- sha256sum -c SHA256SUMS .
No finite-to-infinite inference. No actual full global H3 tangent ranks in these tests.
