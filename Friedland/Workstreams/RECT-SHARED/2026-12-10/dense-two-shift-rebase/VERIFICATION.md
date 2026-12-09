# Verification and reproduction
Run `OPENBLAS_NUM_THREADS=1 python -u check.py` and `python arithmetic.py` from this package. Exact modular arithmetic using NumPy and Numba; no rank-dependent reseeding. The initial streaming command did not execute; ordinary command completed all logged cases. The arithmetic classification checks H3 allocation conditions only. No local Lean verification or official submission. Source and log Git blobs in the executed local directory:
gate.py c358e96ff13b69aba1b4b04d7c265f7b1d361aa5
check.py 896c9948b113f571a93fd1cacd05e249337b72d8
arithmetic.py 754e59fdab0a446b482b0b04391ec816941fc4e8
check.log 79dee79f2593dd391115c65937990cb172887ee7
arithmetic.log d8a9cbc16c11bf7050f682fdae9d459536a1b246
