# Friedland F-033: exact 2n×2n marked-core residual criterion

This research package **does not** solve Friedland's conjecture and has **not** been Lean-kernel accepted.

Start with `FRIEDLAND_F033_C_N_NPLUS1_RESIDUAL_20261202.md`.

Run from the unpacked directory (Python with numpy and numba; scipy only for optional failed tropical proof experiments):

```bash
OPENBLAS_NUM_THREADS=1 python friedland_C_n_nplus1_residual.py      # 15 exact GF(1009) n=3..17 tests
OPENBLAS_NUM_THREADS=1 python friedland_C_n_nplus1_original.py      # original tangent n=3..8
OPENBLAS_NUM_THREADS=1 python friedland_C_n_nplus1_gamma_audit.py   # determinant scaling n=3..17
OPENBLAS_NUM_THREADS=1 python friedland_C_n_nplus1_right_inverse.py # 4 exact full AB=I certificates
# Optional numerical check of why the naive tropical-leading proof fails:
OPENBLAS_NUM_THREADS=1 python friedland_core_tropical_leading.py
```

The included precomputed logs are integer modular outputs. They are **finite mathematical certificates**, not proofs for all n. The mathematical theorem already established for every n is the exact nullspace equivalence and gamma scaling identity. The general condition det K_n != 0 remains **open**.

`SHA256SUMS.txt` lists SHA256 for every other packaged source or log file. `FRIEDLAND_F033_MANIFEST.json` describes them; `zipfile.testzip()` was also performed at creation.
