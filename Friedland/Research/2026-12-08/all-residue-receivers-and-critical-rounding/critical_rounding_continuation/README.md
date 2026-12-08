# Critical allocation: exact rounding and the remaining mixed map

2026-12-08 JST. Work over C. This package belongs to the continuing
Friedland square-rank investigation. It does not prove every original
critical format, and it does not claim that its covered formats were
previously unknown.

## Mathematical result

For odd `a>=9,m>=a`, put

\[
L=2(m-1),\quad r=\left\lceil\frac{am^2}{a+L}\right\rceil,
\quad H=m^2-r,\quad \sigma=r(a+L)-am^2.
\]

The actual pair and three-slice receiver theorems apply at both
`floor(dH/L)` and `ceil(dH/L)`, for `d=2,3`. The proof checks their
full ranges symbolically, including both nonzero triple residues.

Define

\[
t_2=\lceil2H/L\rceil,\quad t_3=\lceil3H/L\rceil,
\quad p=(a-3)/2,\quad d_0=(-a)\bmod3,\quad
g_0=(a-2d_0)/3.
\]

All pure pair/triple allocations of the first factor are eliminated by

\[
C_* = \min\{p t_2+t_3,\ d_0t_2+g_0t_3\}.
\]

The inequality `C_*<=r` is an actual sufficient condition for the
original critical Jacobian to be surjective, hence for generic rank r.
It is necessary only for this independent pure-block architecture.
The paper also gives a five-phase formula, an exact slack comparison,
and a uniform deficit bound whose leading coefficient is sharp along
an explicit unbounded family of original critical parameters.

When `sigma=0`, the pure gate is equivalent to

\[
\gcd(a,m-1)\in\{1,3\}.
\]

More generally, every independently saturated first-axis block
dimension must be divisible by `gcd(a,m-1)`. The familiar perfect
family `m=(a-1)(a-2)/2` obstructs every proper first-axis partition,
while a retained proof already covers it using a long-axis split.
The obstruction is to an assembly method, not to the tensor conjecture.

For k mixed labels and pure counts n_i, the necessary actual dimension
budget is

\[
\sum_i[Ln_i-d_iH]_+\le\sigma.
\]

All pure counts and pair/triple group choices in this numerical test
are eliminated into at most four affine integer intervals. In perfect
budgets its least numerical mixed count is an endpoint floor formula.
At that floor allocation the partial conormal dimension is actually
`Lk`; maximal rank of the shared mixed long-arm map is a separate,
still-required statement. A one-label independent ceiling deficit
need not be repairable with one mixed label.

## Contents and provenance

- `PROOF.md` contains every symbolic argument and exact scope.
- `rounding.py` implements the closed integer formulas.
- `verify.py` compares them with separate direct ceiling allocation and
  small dynamic programming references.
- `VERIFICATION.json` retains all named inputs and exact results.
- `SOURCE_MANIFEST.json` records the prior proof snapshots and current
  actual local theorem interfaces, including their origin paths and
  SHA-256 hashes. The copies in `sources/` preserve the original bytes.
- `MANIFEST.json` pins this package's files. The underlying actual local
  finite certificate bundles are preserved by the parent continuation;
  this package does not duplicate all of their raw matrices.

The historical comparison distinguishes the earlier range-restricted
ideal gate, the larger multiple-of-three allocation rule, the prior
ideal-allocation obstruction, and the already-solved perfect family.
The general partial-secant framework is due to Abo, Ottaviani and
Peterson, *Induction for secant varieties of Segre varieties*,
Trans. Amer. Math. Soc. 361 (2009), 767–792, arXiv:math/0607191.
No new literature-priority claim or geometric Lean formalization is made.

## Reproduction

Only the Python standard library is required. The code does not draw
random numbers or scan the original parameter range. From any directory:

```sh
python3 /workspace/scratch/811277683bbe/critical_rounding_continuation/verify.py --output /workspace/scratch/811277683bbe/critical_rounding_replay/VERIFICATION.json
```

The expected summary is:

```text
PASS: 8 named critical profiles, 24 independent DP comparisons, 12 four-interval gates
```

The eight formats are `(9,9),(9,10),(11,12),(9,28),(11,45),
(13,66),(15,91),(47,565)`. The two symbolic infinite-family formulas
also have four and two named arithmetic controls respectively. Every
format's floor/ceiling local range is checked. The 24 DP comparisons
use only `(9,9),(9,10),(11,12)`, four mixed-label counts, and their
two admissible group-count choices. These controls check the integer
implementation; the written proofs supply the unbounded quantifiers.

No original tensor matrix or shared-map independence is inferred from
these arithmetic controls.
