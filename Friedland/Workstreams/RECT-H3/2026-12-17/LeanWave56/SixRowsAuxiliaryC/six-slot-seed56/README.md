# SMALL_SEAM: exact finite-field auxiliary transverse chart

This is a **C** certificate for the auxiliary construction, not a Lean result
or a proof of rectangular H3. The witness consists of six diagonal and twenty
additional rank-one products in a 36-dimensional coordinate space over F_1009.
They have rank 26. The fixed coordinate complement makes one 36×36 invertible
matrix. Multiplication by the last 10 columns of its inverse reads the common
10-dimensional quotient. At each moving product the ten pivot-normalized
tangent directions give an invertible 10×10 quotient matrix.

The certificate also checks the six diagonal points' transverse matrices
for reproducibility. These are not additional moving variables in the
200-variable local map. All modular inverses are Gaussian elimination
over a prime field. The appending of the complement, row directions,
elimination ordering and precise generator are fixed by replay.py.
A modular nonzero determinant certifies a nonzero integer determinant,
but the common variable chart, its dominance, and the ensuing
characteristic-zero contact argument still need formalization.

Run python3 replay.py with the standard library only. It reconstructs every
matrix, verifies the stored inverses and cross-checks the full determinants.
