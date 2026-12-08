# Exact critical tail from the full cap-20 paired detector

2026-12-08 JST. This note uses the completed full universal corollary in
`relations/SHARP_RELATION_STRATA.md`, independently reviewed in
`relations/INDEPENDENT_AUDIT.md`. It improves the sufficient odd-square
tail from the frozen cap-128 theorem. It does not assert a complete
solution of Friedland's assigned parent, and the geometric detector
proof is not Lean verified.

## 1. Exact input and resulting threshold

Let a=2s+1 be odd and a>=257. The geometric input is full actual nu3
universal detection for every positive gamma with

    gamma=a (mod 4), 9gamma<=5a-20.                               (1)

It uses exactly k=(3a+gamma)/4 mixed points and 3a homogeneous strip
columns. For each gamma-plane in the entire actual core conormal there
exists an actual width-two head detecting that plane. The head may
depend on the plane. The universal property transfers to a nonempty
open of unrestricted mixed core tuples and intersects the expected-core
rank open. These are the hypotheses of the inherited exact-budget
stacking theorem, not a claim that one head detects all planes at once.

For nu in {1,3}, set

\[
h_\nu=\frac{a+\nu-2}{2},\quad
C=a(a-2)^2,\quad
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

For a positive g with g congruent to -nu a modulo four, define

\[
Z_\nu(g)=a h_\nu^2-\frac{\nu a+g}{4}(a+2h_\nu-2),\qquad
M_\nu(g)=h_\nu+2\left\lceil\frac{Z_\nu(g)}{g}\right\rceil.
\]

Retain the proved nu1 cap and choose the exact largest nu3 cap:

\[
G_1=4\lfloor2a/5\rfloor-a,\quad
K_3=\left\lfloor\frac{8a-5}{9}\right\rfloor,\quad
G_3=4K_3-3a.
\]

Thus G3 is the largest integer congruent to a modulo four satisfying
(1). It is positive for a>=257. Define

\[
T_{20}(a)=\max\{M_1(G_1),M_3(G_3)\}.
\]

**Exact tail theorem.** For every integer m>=T20(a), there exist exactly
R_a(m) actual triples whose original three tangent arms span
C^a tensor C^m tensor C^m. The integer-grid factors and their precise
quantifiers are given in Section 5. In particular the same generic-rank
conclusion follows by the inherited tangent criterion.

A convenient uniform sufficient bound is

\[
\boxed{m\ge
\left\lceil\frac9{10}a^2+\frac{299}{50}a+83\right\rceil.}       \tag{2}
\]

The exact formula T20(a) is preferable in concrete dimensions. Its
leading term remains 9a^2/10; the sharper full detector improves its
linear error and exact endpoints.

## 2. All critical ceiling carries and parity endpoints

Fix nu in {1,3} and a width m congruent to h_nu modulo two. Put

\[
q=\frac{m-h_\nu}{2},\quad r=R_a(m),\quad k=r-aq,\quad
\gamma=4k-\nu a,\quad D=a+2m-2,\quad \sigma=rD-am^2.
\]

Direct polynomial expansion gives

\[
0\le\sigma<D,\qquad
\gamma D=C+4\sigma,\qquad
q\gamma-Z_\nu(\gamma)=\sigma,\qquad
4Z_\nu(g)=C-g(a+2h_\nu-2).                                    \tag{3}
\]

Therefore gamma is the smallest integer congruent to -nu a modulo four
that is at least C/D. In particular gamma>0. The unrounded expression
in M_nu(g) is

\[
h_\nu+2Z_\nu(g)/g
 =\Theta(g):=\frac{C}{2g}-\frac{a-2}{2}.
\]

Thus M_nu(g) is exactly the least integer of parity h_nu that is at least
Theta(g), and

\[
0<\gamma\le g\quad\Longleftrightarrow\quad m\ge M_\nu(g)       \tag{4}
\]

for these widths. This is an exact ceiling statement, including endpoint
equalities; it does not replace gamma by a continuous approximation.

For the parity of h3, (4) with g=G3 applies the proved full detector to
every current remainder. For the other parity, h1=h3-1, the retained
nu1 theorem applies with g=G1. Taking the maximum of the two starts
therefore covers every integer width above T20(a), without selecting a
parity from the displayed common threshold itself.

## 3. Actual core rank and exact-budget stacking

For nu3, (1) gives k=(3a+gamma)/4<=K3<a. The expected unrestricted-core
lemma applies because k-1<a<=s^2=(h3-1)^2. Its conormal dimension is
Z3(gamma), and this dimension exceeds gamma. Indeed

\[
Z_3(\gamma)>a(h_3^2-2a+1)
             =a(s^2-2s)>a>\gamma.
\]

Intersect the unrestricted universal-detection and expected-core-rank
opens. On a common core tuple, each successive actual width-two head
removes min(gamma,current conormal dimension). A smaller current
subspace can be extended to a gamma-plane in the original core
conormal. Equation (3) gives q gamma>=Z3(gamma), so q such heads remove
the entire conormal. The inherited cross-head reconstruction opens can
be imposed simultaneously. The total point count is exactly

    aq+k=r=R_a(m).

All factors in this argument remain actual shared factors, with the
mixed core-tail corrections retained. The proof never starts with an
over-budget construction and removes unexplained points. The nu1
parity uses its already established stacking theorem at the same exact
critical-count interface.

The thresholds give positive q and m>=a. Since both G1 and G3 are less
than a, Theta(Gnu)>(a-2)(a-3)/2>a for a>=257.

## 4. Explicit bound and comparison with the frozen tail

Flooring the exact K3 gives

\[
G_3>\frac{5a-56}{9}>0.
\]

Parity rounding adds less than two. Consequently

\[
M_3(G_3)
 < \frac{9a(a-2)^2}{10a-112}-\frac{a-2}{2}+2.
\]

The exact polynomial division is

\[
\frac{9a(a-2)^2}{10a-112}-\frac{a-2}{2}
 =\frac9{10}a^2+\frac{299}{50}a+\frac{9647}{125}
  +\frac{533232}{125(5a-56)}.                                  \tag{5}
\]

The final rational term decreases for a>=257. At a=257, its sum with
9647/125 and the rounding allowance 2 equals

\[
\frac{2539329}{30725}
 =83-\frac{10846}{30725}<83.
\]

Thus M3(G3) is less than the unrounded right side of (2). The inherited
nu1 bound is

\[
M_1(G_1)\le
\left\lceil\frac56a^2+\frac{11}{18}a+13\right\rceil.
\]

The difference between the two expressions inside the ceilings is
`a^2/15+(1208/225)a+70>0`, so (2) follows for both parities.

The frozen full cap-128 theorem used

\[
G_{3,128}=4\left\lfloor\frac{8a-32}{9}\right\rfloor-3a.
\]

The new exact cap satisfies **G3=G3,128+12** for every a, since the
floor arguments differ by exactly three. M3 is nonincreasing in its
positive cap, so T20(a)<=T128(a). This comparison is uniform and does
not compare only asymptotic coefficients.

For reference, exact values are:

| a | G3 | M1(G1) | M3(G3)=T20 in these rows | Frozen T128 | Explicit bound (2) |
|---:|---:|---:|---:|---:|---:|
|257|137|55,210|60,865|66,719|61,064|
|259|139|55,777|61,408|67,222|62,005|
|301|165|75,018|81,397|87,791|83,424|
|501|273|208,362|228,231|238,735|228,980|
|1,001|553|833,390|902,755|922,791|907,870|
|10,001|5,553|83,333,890|90,027,415|90,222,397|90,077,890|

Every older result remains available. If Told(a) denotes an earlier
proved both-parity start, retain `min(Told(a),T20(a))`, together with
the full earlier one-parity tail and all separately proved opposite
parity bands and isolated formats. For the previously published
maximal-surplus threshold specifically,

\[
G_{3,\mathrm{old}}
=4\left\lfloor\frac{7(a-1)}8\right\rfloor-3a,
\qquad T_{\mathrm{old}}=M_1(G_{3,\mathrm{old}}+2).
\]

At a=257 this older start was 65,666, whereas the present T20 is 60,865.
The new theorem does not claim optimality over all historical bands.

## 5. Original integer-grid factors before the target tensor

Put N=am^2 and r=R_a(m). The preceding spanning construction gives a
nonzero N-square minor of the original three-arm tangent matrix. Every
entry is a product of two actual factor coordinates. That one minor
has total degree at most 2N, hence degree at most 2N in each individual
coordinate. Successive univariate root bounds give a nonzero value
when every factor coordinate belongs to {0,...,2N}.

Equivalently there exist fixed arrays

\[
x\in\operatorname{Fin}(2N+1)^{r\times a},\qquad
y,z\in\operatorname{Fin}(2N+1)^{r\times m}
\]

such that for every complex tensor T there exist complex arrays U,V,W
with

\[
T_{ijk}=\sum_{p=1}^{r}
 \bigl(U_{pi}y_{pj}z_{pk}
      +x_{pi}V_{pj}z_{pk}
      +x_{pi}y_{pj}W_{pk}\bigr).
\]

Natural coordinates in the fixed arrays are embedded in C. The arrays
x,y,z are chosen before the universal quantifier over T, and the point
count is exactly r. All three original tangent arms are present. The
grid bound comes from one original tangent minor, not a product of
auxiliary construction minors. This is a tangent-spanning statement;
it does not assert that every tensor has rank at most the generic rank.

## 6. Provenance, verification and remaining scope

The cap-20 input and its independent review are in this bundle's
`relations/` directory. The retained nu1 tail and unrestricted-core
arguments are in
`../linear-surplus-and-attainable-kernel-jets/root/LINEAR_CRITICAL_TAIL.md`
and its `ferrers/sources/OPENNESS_TRANSFER.md`. The frozen comparison
is `../ci-stability-and-universal-detectors/EXACT_BOTH_PARITY_TAIL.md`;
the detailed historical distinctions remain in that bundle's
`HISTORY_AND_SCOPE.md`. Exact input hashes are recorded in
`TAIL_SOURCE_MANIFEST.json`.

`verify_sharp_tail.py` checks the polynomial identity (5), exact cap
rounding, the parity threshold equivalence (4), critical ceiling
slack identities, padding-cap arithmetic, retained coverage, and the
explicit bound using integers and rational numbers. Its finite width
checks are arithmetic controls, not geometric rank proofs. The new
first-stripe and eleven-slice local results elsewhere in this bundle
are not silently used as a stronger full detector here.

The remaining assigned-parent widths include a<=m<T20(a) for unbounded
odd a, after retaining all historical coverage. Resolving individual
new plane types does not by itself fill those remaining widths.
