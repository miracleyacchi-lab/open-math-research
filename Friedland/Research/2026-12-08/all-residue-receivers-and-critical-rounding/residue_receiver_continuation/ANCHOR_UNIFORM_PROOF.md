# Uniform actual anchors for the two nonzero residues

2026-12-08. The finite anchor and growth certificates below are complete.
This is an explicit application of partial-secant specialization and common
nonzero-minor arguments; literature priority is not asserted.

## 1. The actual anchor system

Work over C. Let `s∈{1,2}`, `n≥2`, `τ=3+s`, and let

\[
b\ge 2n+s+2,\qquad c\in\{s+2,s+3,s+4\},
\qquad p=3n-3.
\tag{1}
\]

In `A⊗B⊗C`, with dimensions `(3,b,c)`, take `τ` full tangent
spaces at actual triples `(x_i,y_i,z_i)`, `p` additional C-only
arms at actual pairs `(X_j,Y_j)`, and `E` A-only arms at actual
pairs `(u_e,v_e)`. The latter two families are literally

\[
X_j\otimes Y_j\otimes C,
\qquad A\otimes u_e\otimes v_e.
\]

Fix the own third factors as follows. If `c=τ−1`, use the coordinate
basis followed by the all-ones vector. If `c≥τ`, use the first `τ`
coordinate vectors. These are, respectively, a projective frame and
an independent ordered list. The first factors and B factors remain
unrestricted actual vectors.

Define

\[
D=3bc-\tau(b+c+1)-pc.
\tag{2}
\]

**Anchor claim.** The generic conormal dimension for this fixed-third-
factor family is

\[
\boxed{[D-3E]_+}\qquad(E\ge0).
\tag{3}
\]

The proof below reduces this statement to 54 specified actual finite
certificates and two perfect growth systems for each `(s,c)`. The
certificates are not samples used to extrapolate in `n` or `b`.

## 2. The two exact growth inputs

Write `Q_i=(x_i,z_i)` for the `τ` actual first/third pairs, with the
fixed third vectors from Section 1. The required inputs are:

| New B width | New C-only pairs | A-only probes | Initial conormal |
|---:|---:|---:|---:|
| 6 | 9 | `3c−2τ` | `3(3c−2τ)` |
| 3 | 0 | `3c−τ` | `3(3c−τ)` |

Both include all `τ` B-only arms `x_i⊗B_new⊗z_i`. In each case the
listed probes give a full actual span, on a nonempty open in the
unrestricted `x_i` and the private new-pair/probe factors. All counts
are nonnegative in the six cases of (1). Since each count is perfect,
full span also proves the stated own two-arm conormal and every prefix
of probes.

These twelve inputs are the literal finite certificates indexed by
`../residue_pooling_continuation/GROWTH_ACCEPTED_INDEX.json`, SHA256
`8101d55ac485222892075960609933412936b377e395850fecb68ae89085a009`.
They use exactly the fixed third-factor patterns in Section 1. Their
complete square matrices have nonzero determinants at both 1009 and
1013. The generator `verify_growth_bases.py` has SHA256
`e43e6a5704d2b8d5b605a52b8b721d773877fcf24b02f1c58797fae5694c1e4c`.
The initial dummy case `(s,c)=(2,4)` had a coincident probe/marked
third-factor line; its retained rank-35 failure is replaced in the
accepted index by the explicit one-coordinate correction in
`repair_dummy_frame_collision.py`, SHA256
`f6bf1854cc960a5c0c0a9f0aaf622a9eb342089930a20cfe556f653a4467eb6e`.
The corrected determinant is 96 modulo 1009 and 474 modulo 1013.
Thus every growth input is a nonzero integer polynomial witness for
the actual map over C; it is not an abstract dimension assumption.

The smallest width-six input `(s,c)=(1,3)` can also be reduced
directly by splitting `B_new=B_3⊕B_3`, allocating four and five C-only
pairs respectively: the two perfect AOP leaves are

\[
T(2,2,2;0;1,4,4),\qquad T(2,2,2;0;0,4,5).
\]

They are true by Abo–Ottaviani–Peterson, Proposition 3.17(iv). Here
the dimensions in `T` are projective; the arm counts are ordered
`(A,B,C)`. The corresponding width-three input is the second leaf
with the A and C arm directions exchanged.

## 3. Literal finite anchor certificates

For each

\[
s\in\{1,2\},\quad n_0\in\{2,3,4\},\quad
h_0\in\{0,1,2\},\quad c\in\{s+2,s+3,s+4\},
\]

put `b_0=2n_0+s+2+h_0`. There are 54 shapes. The file
`ANCHOR_CERTIFICATE_INDEX.json`, SHA256
`50f8ba732c9c67a13dd13546ddc5d270b515a2dfe29736851539a1ebc42af214`,
selects a complete integer actual-factor configuration for each shape,
the same one at both primes 1009 and 1013. It records the exact source
file and hash of each of the 108 prime certificates.

Each selected certificate contains the actual own triples, the actual
C-only pairs, the actual A-only pairs, and nonzero square minors of the
literal arm matrix at

\[
E=0,\qquad E=\lfloor D/3\rfloor,
\qquad E=\lceil D/3\rceil,
\tag{4}
\]

with duplicate thresholds omitted. Rows use the lexicographic tensor
basis. Columns are the actual outer products for all free coordinate
directions of each arm. Expected ranks enter only as a comparison after
the literal matrix has been formed and eliminated; no expected quotient
matrix is substituted. Both the row/column indices and the nonzero
determinant modulo the prime are saved. Thus each certificate proves a
nonzero integer polynomial minor, and hence a complex witness.

The generator is `verify_anchor_residue_bases.py`, SHA256
`7695b9972d7f83303763b8c67d79b6ecc9b776860ede682f19c2657ec837ba04`.
Its literal linear-algebra helper is `verify_anchor4_bases.py`, SHA256
`0ef54b340fdc213cbe16ac46db7fe1d2949442045c85c8e9f34a8f2ad76c5036`.

The first fixed-pattern attempt put all marked first factors on one
conic, and 47 of the 54 shapes passed at both primes. Seven special
configurations had rank drops. Their complete records are retained.
For precisely those seven shapes, the additional C-only first factors
were changed once by the explicit deterministic rule

\[
(1,\lambda,\lambda^2)\longmapsto
(1,\lambda,\lambda^2+\lambda^3).
\]

No new random numbers were drawn and no retry loop was used. All seven
new configurations pass all thresholds at both primes. The exact changes
and results are in `anchor_residue_repairs/`, generated by
`repair_anchor_residue_factors.py`, SHA256
`ada69a403cd7f409e74cc5221feb5d40fa45838e62ccff827fa23fed9a4a0072`.
The initial drops do not assert generic tensor defects or a classification
of all conic specializations.

### Why the two thresholds give all E

Let `E_−=floor(D/3)` and `E_+=ceil(D/3)`. Every A-only arm has
dimension at most three. The general dimension count gives conormal
at least `[D−3E]_+`. The certificate at `E_−` attains this bound,
so the initial conormal has dimension exactly `D`, and every prefix
of its first `E_−` probes gains exactly three independent conditions.
The `E_+` certificate fills the remaining `D mod 3` conditions; it
uses the same configuration and probe sequence. Extra probes can be
appended after saturation. This proves (3) for each finite base.

In particular, when `D` is not a multiple of three, full span at
`ceil(D/3)` alone has **not** been used to assert the floor-prefix rank.

## 4. Growth with the same actual Q pairs

Embed the old B space in `B_old⊕B_new`. Keep each own B factor in
`B_old`, and support any new C-only pair on `B_new`. The full own
tangent restricts to its old full tangent on `B_old`; on `B_new` it
supplies exactly its actual B-only arm from `Q_i`. The original own
A and C arms, and the old additional C-only pairs, are supported on
`B_old`. This is an exact direct-sum decomposition of the dual
conormal equations.

The width-six input therefore implements

\[
(n,b,p,D)\longmapsto(n+3,b+6,p+9,D+3(3c-2\tau)),
\tag{5}
\]

with `3c−2τ` new A-only probes. The width-three dummy input implements

\[
(n,b,p,D)\longmapsto(n,b+3,p,D+3(3c-\tau)),
\tag{6}
\]

with `3c−τ` probes.

The old certificate and each new growth certificate are nonzero
polynomials on one common irreducible affine space of all actual own
first factors `x_i`, the old own B factors, and the private added factors.
The fixed `z_i` are the same in all components. Their nonzero polynomial
product gives a common choice. One does not freeze the first factors to
the conic used by one finite witness, and does not replace the shared
`Q_i` by independent abstract matrix spaces.

Each growth block has conormal dimension a multiple of three and a
perfect probe sequence. Order all those probes before the base probes.
The direct-sum decomposition then gives gain exactly three at every
prefix until the possible final incomplete base block, which is handled
by Section 3. This proves all-E interpolation under any number of the
two growth operations.

## 5. Exact reduction of arbitrary n and b

For the parameters in (1), set

\[
n_0=2+((n-2)\bmod3),\qquad
k=\frac{n-n_0}{3},
\]

\[
H=b-2n-s-2\ge0,\qquad h_0=H\bmod3,
\qquad \ell=\frac{H-h_0}{3}.
\]

Start from the certified base `(n_0,b_0=2n_0+s+2+h_0,c)`.
Apply (5) exactly `k` times and (6) exactly `ℓ` times. The resulting
dimensions and additional-pair count are

\[
n_0+3k=n,\qquad b_0+6k+3\ell=b,
\qquad (3n_0-3)+9k=3n-3.
\]

This reaches every parameter in (1), proving (3) using the two growth
inputs from Section 2. The reduction is symbolic and has
no upper bound on `n`, `b`, or the probe count.

## 6. Relation to the complete residue construction

The role of this anchor is to absorb the final one or two global marked
labels and the only possible remainder modulo three in the conormal
dimension. Ordinary three-own C3 packets and pooled groups of three
three-own C2 packets can then be filled with a number of probes whose
total contribution is divisible by three. Their common actual pair
opens, plus the anchor open above, must all be intersected in the global
construction. This file proves the anchor interface; it does not silently
replace those separate packet inputs or the final global arithmetic.

The original square conjecture, the selection of all local own counts,
and mixed-arm recovery remain separate questions. No geometric Lean
formalization is asserted.

## Source

H. Abo, G. Ottaviani, C. Peterson, *Induction for secant varieties of Segre
varieties*, Trans. Amer. Math. Soc. 361 (2009), 767–792; arXiv:math/0607191v3,
Theorems 3.4–3.5 and Proposition 3.17.
https://arxiv.org/html/math/0607191v3
