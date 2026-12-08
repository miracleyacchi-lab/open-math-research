# Arbitrary common-core widths: exact bounds and an equal-reserve obstruction

2026-12-08 JST. This is a limitation of the specified actual-factor head/core family, not a defect statement about the ambient tensor variety. The result is uniform in the common-core width. It does not extrapolate from finite rank computations.

## 1. Parameters and the critical surplus

Let a>=7 be odd, a<=m, and put

\[
r=R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\quad D=a+2m-2,\quad C=a(a-2)^2,
\quad\sigma=rD-am^2.
\]

Then 0<=sigma<D. Choose an integer common-core width h with 0<=h<=m and h=m modulo two, and write

\[
q=(m-h)/2,\quad \nu=2h-a+2,\quad k=r-aq,
\quad\gamma=4k-a\nu.
\]

There are q width-two head blocks with a pure full points each, and k common mixed full points in the h-square core. Only choices with k>=1 and positive support dimensions describe the restricted family used below. Direct cancellation gives the h-independent identity

\[
\boxed{\gamma=4r-2am+a(a-2),\qquad
\gamma D-C=4\sigma.}
\tag{1}
\]

Consequently gamma is the least integer greater than or equal to C/D in the residue class

\[
\boxed{\gamma=1\pmod4\text{ if m is odd},\qquad
\gamma=3\pmod4\text{ if m is even}.}
\tag{2}
\]

It is positive and is nonincreasing as m increases within one parity. Increasing h by two changes nu by four and k by a, but leaves gamma unchanged. For the unrestricted expected core value

\[
Z=ah^2-k(a+2h-2)
\]

one still has

\[
4Z=C-\gamma(a+2h-2),\qquad \gamma q-Z=\sigma.
\tag{3}
\]

Thus a core defect Delta relative to Z can be paid at the critical count only when Delta<=sigma. Choosing h does not change that critical slack.

## 2. Actual restricted-core bounds for every h

Impose codimension gamma in each of the three core factors. Thus all mixed marks lie in support dimensions

\[
p=a-\gamma,\qquad b=h-\gamma,\qquad b.
\]

Positive mixed factors require p,b>=1. If these fail, this reserved family is unavailable. Since gamma<a and k>=1, the identity 4k=a*nu+gamma also implies nu>=1; negative odd nu would give k<0. Let T0 be the central tangent sum of its k marks in p-by-b-by-b. The actual tangent-sector identity from `../sources/RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md` gives, generically within these supports,

\[
\boxed{K=ah^2-\dim T_0
-\gamma\min(k,b^2)-2\gamma\min(k,pb),}
\tag{4}
\]

where K denotes the dimension of the core conormal after all mixed core arms. Generic pair-product ranks and any central tangent-rank open coexist in the same irreducible space of actual factors.

The central capacity immediately yields

\[
\boxed{K-Z\ge
[k(p+2b-2)-pb^2]_+
+\gamma[k-b^2]_++2\gamma[k-pb]_+.}
\tag{5}
\]

There is also a simple constructive upper bound. The integer p is even. If k>=pb/2, split the p-axis into p/2 pairs and put b points in each pair. The exact pair theorem fills each local 2-by-b-by-b space; append extra points if needed. Hence the central space is full. Intersecting with the pair-product opens proves

\[
\boxed{k\ge pb/2\quad\Longrightarrow\quad
K=ah^2-pb^2-\gamma\min(k,b^2)-2\gamma\min(k,pb).}
\tag{6}
\]

For b=1 the central space is full as soon as k>=1, since one first arm fills it. Formula (6) is then valid without its displayed sufficient point count.

When k<pb/2 and b>=2, put P=p/2, t=floor(k/P), u=k-Pt. An explicit central-corank upper bound is

\[
c_0=(P-u)f_t+u f_{t+1},
\]

where the exact pair formulas with k total marks are

\[
f_0=2[b^2-k]_+,\quad
f_1=[(b-1)^2-k+1]_++[b^2-k]_+,
\]
\[
f_j=[2b^2-2k-2j(b-1)]_+\quad(2\le j\le b).
\]

Substituting dim T0>=pb^2-c0 in (4) gives an actual upper bound for K. These inequalities provide all-h core bounds, independently of any proposed detector.

## 3. A detector-independent unused-sector bound

Every tensor sector with at least two unused covector factors annihilates all mixed core tangents. Their direct sum has dimension

\[
\gamma^2p+2\gamma^2b+\gamma^3
=\boxed{\gamma^2(a+2b)}.
\tag{7}
\]

For nu>=1, the old radial interpolation full-row-rank witness extends to any h>=(a-1)/2 by giving the extra core coordinates zero tails. Thus the pure constraints leave all core forms available and a*nu strip parameters per head block. The cross-head determinant open is unchanged. Imposing the k mixed core tangents leaves K+a*nu*q coordinates; imposing the 4kq mixed head equations can remove at most that many equations. Hence the original full conormal in this reserved family has generic dimension at least

\[
\boxed{K-\gamma q\ge\gamma^2(a+2b)-\gamma q.}
\tag{8}
\]

No optimal Schur-family theorem is assumed in this lower bound. Even a hypothetical detector removing gamma dimensions per block cannot do better. Rank cannot increase at a specialization outside the generic determinant open, so a positive lower bound also excludes special pure parameters in this same irreducible family.

Using h=gamma+b and q=(m-gamma-b)/2, a necessary condition for full span is therefore

\[
\boxed{m\ge(2a+1)\gamma+(4\gamma+1)b.}
\tag{9}
\]

Since gamma is odd, b is positive even for odd m and positive odd for even m. The smallest possible b is two or one, respectively.

## 4. Uniform obstruction for every m<=a squared

**Theorem.** For every odd a>=7 and every integer a<=m<=a^2, no choice of h in the head/core family with codimension-gamma reserves in all three core factors can have a full tangent span at R_a(m).

The assertion concerns this restricted family. It does not contradict a full span constructed with different marks or a different reserve mechanism.

### 4.1 Odd widths

At m0=a^2, (1)--(2) give

| a modulo 8 | gamma0 | epsilon in gamma0=(a+epsilon)/2 |
|---:|---:|---:|
|1|(a+1)/2|1|
|3|(a-1)/2|-1|
|5|(a-3)/2|-3|
|7|(a+3)/2|3|

For example, the quotient determining the ceiling is

\[
\frac C{2a^2+a-2}
=\frac{2a-9}{4}+\frac{29a-18}{4(2a^2+a-2)},
\]

whose last term is strictly between zero and one half for a>=7. This proves the table in the residue class one modulo four.

For any smaller odd m, gamma>=gamma0. Since b>=2, condition (9) would require

\[
a^2\ge(2a+9)\gamma_0+2.
\]

The right side minus a^2, in the four rows of the table, is respectively

\[
\frac{11a+13}{2},\quad\frac{7a-5}{2},\quad
\frac{3a-23}{2},\quad\frac{15a+31}{2}.
\]

All are positive in the stated residue classes: the weakest third row first occurs at a13 in the target range. Thus all odd m<=a^2 are excluded.

### 4.2 Even widths

At m0=a^2-1 the corresponding table is

| a modulo 8 | gamma0 | eta in gamma0=(a+eta)/2 |
|---:|---:|---:|
|1|(a-3)/2|-3|
|3|(a+3)/2|3|
|5|(a+1)/2|1|
|7|(a-1)/2|-1|

Indeed

\[
\frac C{2a^2+a-4}
=\frac{2a-9}{4}+\frac{33a-36}{4(2a^2+a-4)},
\]

again with remainder between zero and one half. Use residue three modulo four. For a=3,5,7 modulo eight, even the minimum b=1 makes the right side of (9) exceed a^2-1, by (11a+19)/2, (7a+9)/2, and (3a-1)/2 respectively.

It remains to treat a=1 modulo eight, hence a>=9. If b>=3, the excess is at least (7a-31)/2>0. If gamma>=gamma0+4, the excess even at b1 is at least (15a+29)/2>0. Therefore the only possible escape is

\[
\gamma=\gamma_0=(a-3)/2,\quad b=1,\quad
h=(a-1)/2,\quad\nu=1,\quad k=3(a-1)/8.
\tag{10}
\]

Here both mixed long-factor supports are one dimensional, and k<=p=(a+3)/2. The actual central tangent space is full; the two first/long pair-product spans have rank k, and the long/long pair-product span has rank one. Thus

\[
K=ah^2-a-2\gamma k
=\gamma\{a(h+1)-2k\}.
\]

At m0=a^2-1, with q0=(m0-h)/2, direct substitution gives

\[
\boxed{K-\gamma q_0=\gamma>0.}
\tag{11}
\]

Smaller even m with the same gamma decrease q. Larger gamma or b was already excluded. This completes the proof. Throughout this range a feasible reserve implies nu>=1, as follows from the two surplus tables and h>=gamma+1; thus the radial argument used above applies.

## 5. Exact all-h core formula at m=a squared

At m=a^2 let epsilon have the odd-width table value. Every feasible b is positive even, and

\[
\gamma=(a+\epsilon)/2,\quad p=(a-\epsilon)/2,
\quad h=\gamma+b,\quad\nu=2b+\epsilon+2,
\]
\[
\boxed{k=\frac{ab}{2}+\frac{(2\epsilon+5)a+\epsilon}{8}.}
\tag{12}
\]

For every b>=2 one has k>=pb/2. In fact eight times their difference is
2(a+epsilon)b+(2epsilon+5)a+epsilon, positive even in the weakest epsilon=-3 case. Thus (6) is exact for all h under consideration. Equivalently,

\[
\boxed{K=\gamma^2(a+2b)+\gamma[b^2-k]_+
+2\gamma[pb-k]_+.}
\tag{13}
\]

This is more precise than an expected-core parameter count. It includes all pair-product saturation losses.

The bound K-gamma*q is strictly increasing as b ranges over the eligible values b>=2. Its first term is strictly increasing. The positive part [pb-k]+ is nondecreasing, or identically zero. Also b^2-k is an upward quadratic which is negative at b2; its positive part is therefore nondecreasing for b>=2. Consequently the best possible h within this family is always b2. The resulting **lower bounds on the final conormal**, even granting every possible Schur row, are

| a modulo 8 | Best h | nu | Minimum K-gamma*q |
|---:|---:|---:|---:|
|1|(a+5)/2|7|(a+1)(11a+13)/8|
|3|(a+3)/2|5|(a-1)(7a-5)/8|
|5|(a+1)/2|3|(a-3)(a+1)/2|
|7|(a+7)/2|9|(a+3)(15a+31)/8|

For the third row the first/long pair products have rank k<pb, which accounts for the extra term beyond the unused-sector bound. In particular nu5 or nu7 does not rescue m=a^2. Letting nu grow with a increases the obstruction, rather than allowing the critical slack to pay it.

## 6. A sharp arithmetic boundary and its remaining geometric lemma

Let a=1 modulo eight, a>=9, and put

\[
\boxed{m_*=a^2+1,\quad h=(a-1)/2,\quad\nu=1,
\quad\gamma=(a-3)/2,\quad k=3(a-1)/8.}
\tag{14}
\]

Then b=1 and p=(a+3)/2. With q*=(m*-h)/2, the same exact core calculation gives

\[
\boxed{K=\gamma q_*.}
\tag{15}
\]

The candidate count aq*+k is exactly R_a(m*): its slack is a(k-1), which is nonnegative and strictly below D=a(2a+1). Thus the critical slack pays the entire actual core defect K-Z=a(k-1), exactly. All h with b>=3 still fail the unused-sector bound at this width. Hence (14) is the only possibly successful equal-reserve common-core choice at this boundary.

This is a **positive reduction, not a full-span theorem**. It would be enough to prove that actual head blocks, with these same mixed marks, remove gamma dimensions from every residual gamma-plane. The old scalar-copy detector does not prove this: its slice cost is too large, and the old degree condition h>=gamma+3 fails because h=gamma+1.

The boundary geometry is especially concrete. Normalize the independent mixed first factors to e1,...,ek and both mixed long factors to one starred vector. Its core conormal consists of forms satisfying

\[
F(-,*,*)=0,\quad F(e_l,*,-)=F(e_l,-,*)=0\quad(1\le l\le k).
\]

For the old nu1 radial specialization and a k-by-a mixed first-coordinate matrix X, the homogeneous star equations have the literal matrix

\[
H=\begin{pmatrix}X\\XT\\XT^{-3}\\XT^{-1}\end{pmatrix},
\qquad T=\operatorname{diag}(t_1,\ldots,t_a).
\tag{16}
\]

On a fully unused rank-one test form, the two core-tail correction terms vanish for the stated reason. Its inhomogeneous column has the form
(0,0,XQ,XT^2Q)^T, where Q is the actual radial response vector determined by the pure tails. The missing lemma is a maximal augmented-rank statement for these actual response vectors, with the same mixed marks and the requisite Borel ideals. The response vectors must not be replaced by freely assignable abstract columns.

The separate note `SMALLER_RESERVE_POSITIVE_REDUCTION.md` records another possible escape: reserve and guarantee fewer rows than the critical surplus, using the otherwise discarded critical slack. This changes the architecture and is not excluded by the theorem above.
