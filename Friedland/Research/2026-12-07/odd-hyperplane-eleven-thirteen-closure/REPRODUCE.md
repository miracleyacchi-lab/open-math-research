# Reproduction

The acceptance scripts use Python and NumPy and exact modular arithmetic.
No floating-point singular-value threshold is used. Run from the indicated
directory. Source factor files, logs and theorem boundaries are included.

## Integrity only

```sh
python3 verify_manifest.py
```

This checks every saved body against the bundle manifest and does not
claim to check the mathematics. All source paths in proof-audit notes are
provenance of the original session; exact copies of the active geometric
dependencies are under sources/ or thirteen_closure/dependencies/.

## Accept the saved a=11 factors independently

From eleven_closure/:

```sh
OPENBLAS_NUM_THREADS=1 python3 replay_independent.py
```

Expected:14 certificates,232 local blocks,7,986 ordered cross-head pairs.
It reconstructs all local derivatives, actual core kernels and cross
operators without importing the producer. Regeneration is optional:

```sh
OPENBLAS_NUM_THREADS=1 python3 generate.py
```

For the three saved full-original-matrix controls, compile the retained
independent source (no prebuilt binary is committed):

```sh
c++ -std=c++17 -O2 literal_jacobian.cpp -o /tmp/friedland_literal_jacobian
/tmp/friedland_literal_jacobian exports/a11_m11_p1009.txt
/tmp/friedland_literal_jacobian exports/a11_m12_p1009.txt
/tmp/friedland_literal_jacobian exports/a11_m15_p1009.txt
```

The expected full ranks are1331,1584,2475. The exports use the same
factor points checked by the local certificate verifier, with a harmless
reversal of point order inside each head.

## Accept the saved a=13 factors and torus witness

From thirteen_closure/:

```sh
OPENBLAS_NUM_THREADS=1 python3 independent_thirteen.py
OPENBLAS_NUM_THREADS=1 python3 independent_torus13.py
python3 check_anchors.py
```

Expected:21 finite certificates,361 local blocks,12,214 ordered
cross-head pairs. Exactly18 of these cross determinants need prime1013
for a rational nonzero witness; all local/core determinants are already
nonzero modulo1009. The torus check accepts125 consecutive three-column
minors and one final nonzero column on a376-dimensional core.

The final close_thirteen.py generator already covers all21 finite
certificates. supplement_thirteen.py is retained as a historical-stage
record and must not be appended to the completed generation summary.

## Uniform proofs: check arithmetic and explicit detector calculations

From the bundle root:

```sh
python3 odd_anchor/verify.py
OPENBLAS_NUM_THREADS=1 python3 check_nu3_detector.py
OPENBLAS_NUM_THREADS=1 python3 check_nu3_three_detectors.py
```

The first script checks6,411,680 exact finite arithmetic cases and larger
quotient-jump endpoints. The arbitrary-parameter conclusion comes from
odd_anchor/PROOF.md, not extrapolation. Each detector script checks six
literal radial/head matrices at a=11,15,19 and primes1009,1013. These
are local determinant audits, not dense global Jacobian tests at the
large tail endpoints.

The geometric argument for arbitrary a=4u+3 is in
nu3_schur_hyperplane_span.md and its independent review. No new Lean
proof of those geometric statements is supplied by this bundle. The
original assigned parent remains open.
