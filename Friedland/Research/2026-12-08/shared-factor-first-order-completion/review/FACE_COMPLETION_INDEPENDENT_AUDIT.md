# Independent audit of exact moving-face completion

2026-12-08 JST. Reviewed the full [face proof](../face/PROOF.md), the
literal verifier and its final report. No correction is required. This
is an independent reconstruction of the argument, not an additional
large numerical search or a claim of uniform completion.

## Exactness at every nonzero parameter

The three actual column classes give precisely

\[
\begin{pmatrix}J_{\rm old}&0&N\\ \tau C_f&Q&0\end{pmatrix},
\qquad \operatorname{im}J_{\rm old}=W_0.
\]

The old second-arm columns have no derivative. The new second factors
are in the added space, so their first/third arms have no old-face
component. These two facts justify both zero blocks; they are actual
support statements, not generic independence assumptions.

For a right inverse \(R\) and kernel basis \(Z\), the columns \([R,Z]\)
are a basis of the old column domain. Eliminating the old-face entries
of \(N\), then the lower entries of the old pivots, leaves exactly
\([Q,\tau C_fZ,-\tau C_fRN]\). There is no higher-order remainder.
For every nonzero complex \(\tau\), scaling its last two blocks gives
the same rank. At zero the cokernel is \(W_1/\operatorname{im}Q\),
and every kernel vector has old component \(Z\alpha-RNs\), with
its independent \(Q\)-component in \(\ker Q\). Thus these two blocks
are exactly the first-order map on the actual kernel and cokernel.
The asserted rank identity follows for all \(\tau\ne0\), not just
for a generic parameter. A different choice of \(R\) adds a combination
of the \(C_fZ\) block and does not change its quotient image.

This argument correctly requires the new points' pure-added-space
placement. It does not establish the same identity for arbitrary new
old-face tails.

## Shear quotient

The triangular shear sends \(y+f\) to \(y+f-\tau\phi(y)\), fixes
the new points, and sends every full tangent span to the other family's
span. Its inverse exists for every \(\tau\). For a pure-shear velocity
\(H=\phi Y\), the rank is constant, so the preceding exact theorem
gives \(\kappa_{\phi Y}=0\). Linearity gives equality of the actual
maps \(\kappa_{H-\phi Y}=\kappa_H\), with the same zero-parameter
kernel and cokernel.

Restriction to \(\ker Y\) is onto and has kernel precisely the maps
factoring through \(Y\). Extension from \(\operatorname{im}Y\) to
the old second space proves the natural quotient
\(\operatorname{Hom}(\ker Y,F)\) and dimension \(h(r-\operatorname{rank}Y)\).
The statement normalizing any independent set of old \(y_i\)'s is valid.
The separate argument that old fullness and \(r<AC\) force
\(\operatorname{rank}Y=B\) also checks: otherwise the old second-space
quotient receives only \(r<AC\) first/third products.

## Capacity and exact finite minima

For a moving label with nonzero \(x_i,z_i,f_i\), the derivative image
has dimension \(A+C-1\). Its radial line belongs to the old added-space
second arm already present in \(Q\). Thus each label contributes at
most \(A+C-2\) to the quotient, proving the stated capacity bound.
Nonzero full-point factors are explicitly assumed, so no degenerate
vertex case is silently included. For arbitrary new old-face tails the
same image containment proves the capacity bound without using the
special exact rank theorem.

The frozen-face lower bound gives the following universal initial
deficits and per-label capacities for the three stated extensions:

| Old dimensions and count | Universal deficit | Capacity | Required moved labels |
| --- | ---: | ---: | ---: |
| \((6,8,6;16)\), \(h=2,K=2\) | 16 | 10 | 2 |
| \((4,4,4;7)\), \(h=2,K=1\) | 10 | 6 | 2 |
| \((5,6,5;11)\), \(h=2,K=2\) | 8 | 8 | 1 |

The exact pair formula gives those deficits generically, including
the distinct \(K=1\) formula \([9-7]_++[15-7]_+=10\). The integer
witnesses attain the lower movement counts. Nonzero modular minors
imply nonzero characteristic-zero minors; the universal bounds make
the recorded deficits and gains exact in characteristic zero as well.
Hence these are genuine finite minima for the stated extension class,
not minima inferred from testing only a few movement counts.

## Verifier and scope

Read the verifier and final PASS report. It constructs and checks the
old right inverse and kernel, the quotient annihilator, the actual
first-order matrix, and separately assembled full Jacobians. The sign
of its second quotient block is immaterial to its rank computation.
The same fixed integer factors are used at primes 1009 and 1013, with
no rank-dependent retries. Both primes give the displayed gains;
\(\tau=2\) and the zero-gain common-shear controls pass. No redundant
replay was needed for this review.

The unresolved assertion is whether the constrained linear space
\(H\mapsto\kappa_H\) contains an onto map for suitable seeds in every
required format. The proof explicitly retains this obligation and
does not replace its correlated entries by arbitrary matrix entries.

Reviewed SHA256 values:

* `face/PROOF.md`: `68989123ee475ac786f2ae7c81f789f8c7f1db132d01b71264f501f98fd5e4df`
* `face/verify.py`: `87fe54a72c92a0891df4c1566195bdeb4ff168e09531fca375923ddd29cc5e33`
* `face/VERIFICATION.json`: `3b1d85efaab29d003716e2b0f939bfe6a6151d5206f84a9d6c94b6163faa6c57`
