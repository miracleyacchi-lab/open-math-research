# Actual first-stripe controls beyond the common first reserve

2026-12-08 JST. These controls use the original radial and mixed equations
for actual factors. They deliberately include first covectors outside the
common reserve. They provide finite characteristic-zero witnesses via
nonzero modular minors, together with two exact obstructions to particular
head choices. They do not infer an all-dimensional universal theorem from
finite ranks.

## 1. Sources and reproduction

Run from the repository root:

    python -u Friedland/Research/2026-12-08/beyond-common-reserve/controls/first_stripe_controls.py

The verifier is [first_stripe_controls.py](first_stripe_controls.py); its
executed output is [FIRST_STRIPE_CHECKS.json](FIRST_STRIPE_CHECKS.json).
The output records the verifier and imported utility SHA-256 hashes,
factor-generation recipes, exact prime, all ranks, and nonzero square
determinants. The only imported project utility is the literal system
builder in
[experiment_pair_gadget.py](../../linear-surplus-and-attainable-kernel-jets/nu3/experiment_pair_gadget.py).

The mathematical equation sources are
[NONZERO_TAIL_PAIRED_REDUCTION.md](../../linear-surplus-and-attainable-kernel-jets/nu3/NONZERO_TAIL_PAIRED_REDUCTION.md)
and [GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md](../../linear-surplus-and-attainable-kernel-jets/nu3/GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md).
The earlier
[literal stripe controls](../../ci-stability-and-universal-detectors/nu3/literal_stripe_controls.py)
tested first covectors in the common reserve and nonzero special-long
corrections. The present controls test a different obligation: arbitrary
first directions with both long covectors reserved.

## 2. Why non-reserved first covectors satisfy the actual core equations

Write \(a=2s+1\), \(h=s+1\), \(\rho=s-1\), and \(L=s+1\).
All mixed long factors are the actual special coordinate pairs
\((e_0,e_0)\) or \((e_1,e_1)\). For a reserved B covector \(\beta\),
a reserved C covector \(\chi\), and any first covector \(\alpha\), put

\[
F=\alpha\otimes\beta\otimes\chi .
\]

At a mixed point \((x,e_e,e_e)\), its three original core contractions
are

\[
F(-,e_e,e_e)=\alpha(-)\beta(e_e)\chi(e_e)=0,
\]
\[
F(x,-,e_e)=\alpha(x)\beta(-)\chi(e_e)=0,\qquad
F(x,e_e,-)=\alpha(x)\beta(e_e)\chi(-)=0 .
\]

They vanish regardless of \(\alpha(x)\). The verifier evaluates all
three contractions with the actual factor arrays and checks every entry.
The corresponding mixed core-tail correction terms also vanish, for
the same reserved-long reason. No condition \(X\alpha=0\) is imposed
on the outside source directions.

The common reserve is \(W=\operatorname{ann}(\operatorname{rowspan}X)\).
Every positive example contains all of \(W\), and
\(\operatorname{rank}(XU)=\gamma-\dim W>0\) for its first-source
matrix \(U\). This explicitly checks that the new source is not a
renamed old common-reserve example.

For the four-slice residue case, there are two nested actual row spans:
\(H_0\) for star/star marks and \(H_1\) for E/E marks, with
\(H_0\subset H_1\) and codimension one. In that case the relevant
fixed first stripe contains
\(W_0=\operatorname{ann}H_0\), whose dimension is
\(\delta+1\), as well as \(W=\operatorname{ann}H_1\) of dimension
\(\delta\). The finalized verifier checks containment of **the entire
star reserve \(W_0\)** in every source, not only containment of \(W\).

## 3. The actual head and the independent reduced-system check

The pure tails are the pinned literal tails

\[
Y_{\rm res}=(t^L,\ldots,t^{2s-1}),\quad Y_0=t^3,\quad Y_1=t^2,
\]
\[
Z_{\rm res}=(t^3,\ldots,t^{s+1}),\quad Z_0=t,\quad Z_1=t^{s+2}.
\]

The positive tests use a single reserved cell with tails \(T^L\) and
\(T^4\). The exact no-overflow radial response is then

\[
g(F)=D^{L+2}\alpha,\qquad D=\operatorname{diag}(t_i).
\]

The original radial equations are solved separately in every first slice.
Their rank is checked to be \(a-1\); their three-dimensional homogeneous
solution spaces form the actual \(4k\)-by-\(3a\) matrix \(H\). The
actual particular responses form \(B\). Since
\(4k=3a+\gamma\), the full detector certificate is

\[
\operatorname{rank}H=3a,\qquad
\det[H\mid B]\ne0 .
\]

An independently assembled matrix uses the four special vectors
\((p_0,p_1,q_0,q_1)\), the actual equations \(Xp_e=XDp_e=0\) and
\(Xq_e=XD^2q_e=0\) at each mark of type \(e\), and the radial relation

\[
p_0+D^Lp_1-D^3q_0-D^2q_1=-g(F).
\]

Its homogeneous rank is \(4a\). Its augmented rank is checked against
the original system with the expected difference \(a\). This provides
a transcription control without replacing original mixed entries by
independent parameters.

## 4. Executed positive witnesses

There are **20 positive literal witnesses** at prime 1,000,003:
11 general coupled examples and 9 explicit block assemblies. Each passes
the original three-arm core checks, positive outside-first-direction
rank, star-reserve containment, all radial rank checks, full homogeneous
rank, and nonzero augmented determinant.

| Construction | Formats \((a,\gamma)\) |
|---|---|
| General coupled first rows | \((11,7),(21,13),(25,17),(31,19),(37,21),(41,25),(45,29),(59,35),(63,39),(97,57),(101,61)\) |
| Explicit odd chain blocks | \((11,7),(29,17),(31,19)\) |
| One coupled 10-block plus 9-/11-blocks | \((19,11),(21,13),(37,21),(39,23),(41,25),(43,27)\) |

For example:

| \(a,\gamma\) | \(\delta=\dim W\) | \(\dim W_0\) | \(\operatorname{rank}(XU)\) | \(\operatorname{rank}H\) | \(\operatorname{rank}[H\mid B]\) |
|---|---:|---:|---:|---:|---:|
| \(19,11\), explicit 10+9 | 10 | 11 | 1 | 57 | 68 |
| \(21,13\), explicit 10+11 | 11 | 12 | 2 | 63 | 76 |
| \(31,19\), explicit 9+11+11 | 17 | 17 | 2 | 93 | 112 |
| \(43,27\), explicit 10+11+11+11 | 23 | 24 | 4 | 129 | 156 |
| \(101,61\), general coupled | 55 | 56 | 6 | 303 | 364 |

For the general examples choose an integer row matrix \(R=[I\mid M]\),
with the seed and integer range recorded in the output. Its common
reserve has the exact integer basis \([-M;I]\). In the epsilon-four
case, the star span has the additional equation involving the sum of
the last two row directions; the source adds their coordinate
difference, a vector in \(W_0\setminus W\), before any further outside
directions. Thus all claimed containment statements hold over the
rationals, rather than arising accidentally modulo the prime.

## 5. The coupled ten-slice block

This new explicit block avoids the zero-surplus padding failure below.
On ten geometric nodes, let \(H_0\) have the four consecutive-triple
rows of two disjoint five-node chains:

\[
(1,1,1,0,0),\quad(0,0,1,1,1)
\]

in each five-coordinate block. Set \(v=e_1+e_6\), let \(w\) be the
last row of \(H_0\), and pair the first three rows at both special
long points. Add the three actual rows

\[
\text{star}:2w,\qquad \text{E}:w+v,\qquad \text{E}:w-v.
\]

The star row is exactly the sum of the two E rows, so this is the same
nine-mark paired-plus-three-point orbit required by the epsilon-four
construction. Its star span is \(H_0\), its E span is
\(H_1=H_0+\mathbf Cv\), and the first reserve dimensions are six and
five. The block has surplus \(4\cdot9-3\cdot10=6\).

The source adds \(\beta=e_1-e_2\) to \(\ker H_1\). Since
\(\beta\in\ker H_0\setminus\ker H_1\), this is the entire
six-dimensional star reserve. The global raw checks embed the block
with genuine global powers \(L=(a+1)/2\), not with a fictitious local
half-width for the even ten-slice block.

The uniform algebraic reason is that the additional row \(v\), together
with its \(D\) or \(D^2\) translate, kills the two five-chain E kernels.
Then \(p_1=q_1=0\); the remaining radial image is four-dimensional.
The two-by-two Vandermonde minors of
\(H_0D^{-n}C\) give rank four for the allowed high monomials. Thus
\(D^n\ker H_0\) misses this radial image, giving an isomorphism from
the six-dimensional star reserve onto the residual space. The detailed
uniform block and first-stripe assembly arguments belong to the
accompanying proof, rather than being inferred from the table.

## 6. Two exact failures of particular head choices

The output contains two expected negative controls. Neither is a
counterexample to universal detection.

**Separated perfect four-slice padding.** At \((a,\gamma)=(21,13)\),
retain the old perfect four-slice block as a direct summand. Its residual
space is zero. Its star reserve has dimension three and is contained in
the classified first stripe. These three source directions therefore
vanish in the residual quotient. The homogeneous rank is still 63, but
the augmented rank is only 73, so the source response rank is 10 rather
than 13. This explains why the old padding argument cannot simply be
reused after the common-reserve cap is crossed. The coupled ten-slice
block and the general coupled head remove this failure in the examples.

**The lowest reserved cell.** If the long tails are \(T^L,T^3\), the
no-overflow scalar coefficient is
\(\lfloor3/2\rfloor-1=0\). At \((31,19)\), the homogeneous matrix
still has rank 93, but every tested source response vanishes in its
quotient and the augmented rank remains 93. Replacing \(T^3\) by
\(T^4\) gives the positive rank-112 certificate. A zero response for
the first tail choice is a failure of that chosen head, not an
obstruction to the source plane.

## 7. Meaning and limits

The first rows, reserved source bases, and outside covectors have exact
integer or rational definitions. Nodes and tails have integer lifts.
All modular elimination pivots used in the certificates are nonzero.
Consequently the nonzero modular minors lift to nonzero
characteristic-zero minors of the same actual-factor recipes.

The numerical witnesses support the new chain and coupled-block
mechanisms and check their literal equations. A complete cap beyond
\(5a/9\) additionally needs every relevant fixed plane, including
ordinary common-reserve lower ideals with all repeated-index patterns,
and a valid global block assignment. These controls do not declare those
remaining obligations solved and do not alter an active Lean theorem,
the root import file, or the ledger.
