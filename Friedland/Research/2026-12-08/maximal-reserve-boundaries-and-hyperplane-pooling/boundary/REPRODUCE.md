# Boundary detector verification

Run from this directory with Python 3 and NumPy:

```bash
OPENBLAS_NUM_THREADS=1 python verify_all_odd_small_bases.py
OPENBLAS_NUM_THREADS=1 python verify_literal_boundary.py
```

The first script writes `ALL_ODD_SMALL_BASE_CERTIFICATES.json`: 398
nonzero exact minors in the twelve odd first dimensions 9 through 31.
It covers both exceptional ideal types and a superset of all possible
positive overflow coefficients. Every case succeeded on its first
specialization in the recorded run. The certificate data include the
deterministic integer seed, actual selected minor rows, its determinant
modulo 1000003, and the SHA256 of the constructed factors and matrix.

The second script writes `LITERAL_BOUNDARY_CHECKS.json`: twelve
original-radial/mixed systems at first dimensions 9,11,13,15,33,35.
Every homogeneous matrix has rank a and the whole augmented matrix
rank a+rho. The radial equations are solved directly; the predicted
overflow formula is used only for an independent equality comparison.
Both actual core-tail terms appear in the mixed equation construction
and vanish at the checked star specialization.

The infinite-dimensional mathematical argument is in
`ALL_ODD_BOUNDARY_DETECTORS.md`, Sections 3–5. It does not extrapolate
these finite computations. `BOREL_WITH_EXTRA_RESIDUAL_ROWS.md` records
the safe stacking consequence when gamma exceeds rho.

`SOURCE_PROVENANCE.json` pins each unchanged source copy by repository
commit, original path, Git blob and SHA256. The extra preliminary
`verify_cyclic_boundary.py` and its six root-of-unity certificates are
superseded; they are not dependencies of the all-odd theorem.
