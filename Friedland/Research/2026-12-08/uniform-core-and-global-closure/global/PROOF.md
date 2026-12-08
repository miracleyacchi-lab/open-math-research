# All-format integer allocation and the limit of bounded independent clusters

2026-12-08 JST. This note proves a globally valid allocation using retained
actual local pair and triple theorems, states precisely the additional
mixed-map assertion that would imply the full conjecture, and proves an
unbounded obstruction to a different proposed closure mechanism.
The additional mixed-map assertion is **not proved or asserted to be true**
here. In one substantial regime it is simply the original problem after
normalizing a basis. No complete Friedland proof follows from this note.

Direct dependencies are the actual pair theorem in
[exact-pair-rectangular](../../../2026-12-07/exact-pair-rectangular/PROOF.md),
the proportional triple theorem recorded in
[proportional-group-scaling](../../proportional-group-scaling/PROOF.md),
and the simultaneous-factor argument and perfect-budget dimension bound in
[the allocation theorem](../../shared-factor-completion/allocation/PROOF.md).
The triple multiple-of-three input is also explicitly stated as (R2) in
[critical-rounding continuation](../../all-residue-receivers-and-critical-rounding/critical_rounding_continuation/PROOF.md).
These local results are reused, not presented as new local proofs.

## 1. A canonical allocation for every ordered critical format

Let

\[
3\le a\le b\le c\le(a-1)(b-1),\qquad
D=a+b+c-2,\quad r=\left\lceil\frac{abc}{D}\right\rceil,
\]

and put

\[
L=a+b-2,\qquad H=ab-r,\qquad
\sigma=rD-abc\ge0.
\tag{1}
\]

The split axis will be the **largest axis**, of dimension \(c\); the
other two spaces have dimensions \(a,b\). Thus

\[
cH=rL-\sigma.\tag{2}
\]

Write

\[
r=cq+R,\quad 0\le R<c,\qquad
\eta=c\bmod2,\quad p=\frac{c-3\eta}{2},\quad
\varepsilon=\left\lfloor\frac{2R}{c}\right\rfloor\in\{0,1\}.
\tag{3}
\]

Split the \(c\)-space into \(p\) planes and, if \(\eta=1\), one
three-dimensional block. Give each plane

\[
t_2=2q+\varepsilon
\]

pure full labels, and give the triple block, when present,

\[
t_3=3q.
\]

The remaining labels have unrestricted first factors across all blocks.
Their count is exactly

\[
\boxed{k=r-pt_2-\eta t_3=R-p\varepsilon.}\tag{4}
\]

### All the required integer and local-range conditions hold

First \(D\le ab-1\), hence \(r>c\) and \(q\ge1\).
Also

\[
r\le\left\lfloor\frac{ac}{2}\right\rfloor.\tag{5}
\]

For even \(ac\), this follows from \(D>2b\). For odd \(ac\), put
\(d=D-2b=a+c-b-2\ge1\). The required inequality is
\(ac\,d\ge D=2b+d\), and it follows from
\(d(ac-1)\ge ac-1\ge3c-1\ge2b\).
Therefore \(2\le t_2=\lfloor2r/c\rfloor\le a\), and
\(a,b\ge2q\). These are exactly the pair range and the
multiple-of-three triple range needed here.

The stronger bound \(a\ge2q+1\), useful for the proportional-group
reference, holds as well. It is immediate if \(a\) is odd. If \(a\)
is even, \(a\ge4\), and

\[
\frac{ac}{2}-\frac{abc}{D}
=\frac{ac(a+c-b-2)}{2D}
>\frac{a(a-2)}6>1,
\]

using \(D<3c\). Thus \(r<ac/2\), so \(q<a/2\).

If \(c\) is even, (4) is \(k=R\) for \(R<c/2\), and
\(k=R-c/2\) otherwise. Hence \(0\le k<c/2\). If \(c\) is odd,
then \(k=R\) in the lower half, while in the upper half

\[
2\le k=R-(c-3)/2\le(c+1)/2.
\]

Consequently all counts are nonnegative, the number of labels is
exactly \(r\), and always \(k\le\lceil c/2\rceil\). In particular
\(t_i\le r\), so all external-label counts below are nonnegative.
If \(k>0\), then actually \(t_2\le a-1\): equality \(t_2=a\)
would force \(2r=ac\) in (5), which gives \(k=0\) in (4).

## 2. Exact actual baseline and a universally feasible mixed budget

Count all \(r\) first arms and both long arms of the pure labels.
For a block of dimension \(d\) and pure count \(t\), the retained
local theorems apply at the counts above and give exactly

\[
\kappa(d,t)=[dH-Lt]_+.
\tag{6}
\]

The pair formula applies because \(2\le t_2\le a\). The triple
formula applies at \(t_3=3q\), \(q\ge1\), \(a,b\ge2q\).
Every local test sees its own actual first vectors and all the same
\(r\) long-factor pairs. Its nonzero maximal minor pulls back to
the common irreducible factor space; their finite product is nonzero.
Thus the generic baseline conormal is the actual direct sum

\[
K=\bigoplus_i K_i,\qquad
\boxed{\delta=\dim K
=p[2H-Lt_2]_++\eta[3H-3Lq]_+.}\tag{7}
\]

Put \(\nu_i=d_i r/c-t_i\). These numbers are nonnegative: they
equal \(2R/c-\varepsilon\) for a plane and \(3R/c\) for the
triple. Since \(\sum_i d_i=c\),

\[
\sum_i\nu_i=k,\qquad
\kappa_i=[L\nu_i-d_i\sigma/c]_+\le L\nu_i.
\]

It follows that

\[
\boxed{\delta\le kL.}\tag{8}
\]

More precisely,

\[
\delta=kL-\sigma+N,
\quad N=\sum_i[d_i\sigma/c-L\nu_i]_+\le\sigma.
\tag{9}
\]

Thus the arithmetic budget is feasible for **every** ordered critical
format, with no divisibility restriction and including odd split axes.
At a perfect budget \(\sigma=0\), it is exact: \(\delta=kL\).
If \(\delta=0\), the baseline already proves full span. Otherwise
(8) is a dimension bound, not injectivity of the remaining maps.

## 3. One precise sufficient assertion, and why it is still difficult

Write each mixed first factor as \(x_j=\sum_i x_{ji}\). The actual
remaining map is

\[
\begin{split}
\Phi:\ \bigoplus_iK_i&\longrightarrow
\bigoplus_{j=1}^{k}(y_j^\perp\oplus z_j^\perp),\\
\Phi_j((F_i)_i)&=
\left(\sum_iF_i(x_{ji},-,z_j),
      \sum_iF_i(x_{ji},y_j,-)\right).
\end{split}\tag{10}
\]

The already counted first arms put the two outputs in the displayed
annihilators. Every \(K_i\) is defined by the actual same \(y_j,z_j\)
that occur in (10). The first components \(x_{ji}\) vary freely, but
the evaluation maps themselves are not independently prescribed maps.

**Unproved sufficient target.** For the allocation (3)–(4), at every
ordered critical format outside the original excluded
\((3,2h+1,2h+1)\) family, there is an actual choice of factors on the
baseline-rank open for which (10) is injective.

If this target is proved, the original full three-arm Jacobian at
\(r\) points has zero conormal, hence is surjective. Dominance of
the original \(r\)-term parametrization and the usual parameter-count
lower bound give generic rank exactly \(r\). The preceding sections
prove every arithmetic and local-rank hypothesis of this implication.
They do not prove the target. At \(q\ge2\) it also imposes a genuine
restriction on the first factors, so its truth cannot simply be assumed
from the unrestricted conjecture.

### A regime where this is only a normalization of the original problem

When \(q=1\) and \(R<c/2\), the pure label count is exactly \(c\):
two labels per plane and three in the possible triple. The first \(c\)
first-factor vectors of an unrestricted generic configuration are a
basis. Grouping this basis into pairs and a possible triple, followed
by a change of coordinates, gives precisely the canonical pure support.
Conversely the canonical factors lie in the unrestricted space.

Hence, in this regime, the canonical and unrestricted Jacobian maxima
are equal. The target (10) is essentially the original conjecture in
a basis chart. It is not an independently simpler geometric theorem,
even though its dimension and integer bookkeeping have been completed.

## 4. Why fixed-size independent clusters cannot close the general case

Consider any first-axis decomposition into clusters of dimensions
\(d_1,\ldots,d_h\). Allow arbitrary supports and couplings **inside**
each cluster, but suppose each original label's first vector belongs
to one cluster; let \(t_j\) be the number assigned there. This includes
bounded clusters containing several pair blocks and mixed labels,
provided no mixed first factor crosses between clusters.

In cluster \(j\), all \(r\) first arms contribute at most \(d_jr\)
dimensions. Its \(t_j\) own labels add at most \(t_jL\) long-arm
dimensions after the radial line has been counted. Full span requires

\[
t_jL\ge d_j(ab-r)=d_jH.
\tag{11}
\]

At a perfect budget, \(rL=cH\). Summing (11), using
\(\sum t_j=r\) and \(\sum d_j=c\), forces equality in every term:

\[
t_j=\frac{d_jr}{c},\qquad
\boxed{\frac{c}{\gcd(c,r)}\mid d_j.}\tag{12}
\]

The same reasoning holds for either other choice of split axis. It
does not depend on the local rank theorems or on how the internal
mixed equations are solved. Growing the long dimensions while keeping
the first-cluster sizes bounded cannot remove this necessary condition.

### All three reduced denominators can be arbitrarily large

For an integer \(u\ge2\), put

\[
\ell=u^2-1,\quad p=u^2+u-1,\quad w=p^2-2u-2,
\]

and define

\[
\boxed{(a,b,c)=(up,up,\ell w),\qquad r=u^2w.}\tag{13}
\]

Since \(up-1=(u+1)\ell\), one has

\[
c=\ell p^2-2up+2,\qquad
a+b+c-2=\ell p^2,\qquad abc=r(a+b+c-2).
\]

The format is ordered: \(c-a=p(\ell p-3u)+2>0\). It is critical
because

\[
(a-1)(b-1)-c=p^2-1>0.
\]

All dimensions are at least three. Also \(p\) is odd,
\(\gcd(p,u)=\gcd(p,u+1)=1\), and
\(\gcd(p,w)=\gcd(p,2(u+1))=1\). Consequently

\[
\gcd(a,r)=\gcd(b,r)=u,\qquad\gcd(c,r)=w,
\]

so the three reduced denominators are exactly

\[
\boxed{\left(\frac a{\gcd(a,r)},
\frac b{\gcd(b,r)},\frac c{\gcd(c,r)}\right)
=(p,p,\ell).}\tag{14}
\]

Their minimum \(\ell=u^2-1\) is unbounded. Thus, for every fixed
bound on independent first-cluster dimensions, (13) eventually violates
that bound on **all three axes**. In particular, a finite menu of
clusters of fixed first dimensions cannot by itself cover all critical
formats. Cross-cluster mixed supports or unbounded first-cluster growth
would be additional mechanisms, outside the obstruction.

For example \(u=4\) gives \((a,b,c)=(76,76,5265)\), \(r=5616\),
with reduced denominators \((19,19,15)\). No closed first-cluster
decomposition with every cluster of dimension at most ten can give
full rank on any axis. This is a construction obstruction, not a
counterexample to the tensor generic-rank conjecture, and this family
is not claimed to be previously unresolved by other retained methods.

### Every proper independent split of either small axis also fails

There is a stronger, universal local bound. For a cluster of dimension
\(d\), other dimensions \(B,C\), and \(t\le\min(dB,C)\) own labels,
put \(P=\operatorname{span}\{x_i\otimes y_i:i\text{ own}\}\) and
\(Z=\operatorname{span}\{z_i:i\text{ own}\}\). The conormal contains
the subspace

\[
P^\perp\otimes\operatorname{ann}(Z)
\]

before the external first arms are imposed: the first factor kills all
own C-arms, and the second kills all own first and B-arms. Its dimension
is at least \((dB-t)(C-t)\). Each of the \(r-t\) external first arms
costs at most \(d\) dimensions. Therefore, at **every** actual tuple,

\[
\operatorname{corank}_{\rm cluster}
\ge[(dB-t)(C-t)-d(r-t)]_+.
\tag{15}
\]

If the cluster has the exact budget forced by a perfect global split,
\(d(BC-r)=t(B+C-2)\), the expression in (15) equals

\[
t\left[t-\bigl((d-1)(B-1)+1\bigr)\right].
\tag{16}
\]

Apply this to either small axis in (13). Every proper cluster must
have \(d=jp\), \(1\le j\le u-1\), and \(t=juw\), while
\(B=up\), \(C=\ell w\). Here
\(dB-t=2ju(u+1)>0\) and
\(C-t=(\ell-ju)w\ge(u-1)w>0\). The bracket in (16) is

\[
up-j(u^2+u+1)-2\ge u^2-u-1>0.
\]

Thus every proper cluster has positive conormal dimension. No nontrivial
independent-cluster decomposition of either small axis can fill this
family, even with unbounded cluster sizes. Any independent-cluster
approach must use the largest axis, where (14) still forces a cluster
dimension at least \(\ell=u^2-1\). This does not constrain constructions
whose mixed first factors cross between the proposed clusters.

One terminological correction is necessary: in a perfect format,
\(r\mid abc\). Thus \(r>1\) cannot be relatively prime to each of
\(a,b,c\) simultaneously. The relevant unbounded obstruction is (14),
not simultaneous coprimality with \(r\).

This family also illustrates the limitation of Section 3. Here
\(r/c=u^2/\ell=1+1/\ell\), so \(q=1\), \(R=w<c/2\), and
\(k=w\). The canonical mixed-map target is a basis normalization of
the original problem, while every fixed-size independent-cluster
closure fails for sufficiently large \(u\).

## 5. Fixed diagnostics and the remaining obligation

`canonical_check.py` uses the independently assembled original derivative
matrix, fixed integer factors at both GF1009 and GF1013, and no rank-based
retries. Eight admissible \(q\ge2\) controls test the genuinely restricted
canonical support, including even and odd largest axes, both values of
\(\varepsilon\), perfect cases, and \(q=3\). All sixteen matrices have
the predicted baseline rank and full final rank. The script asserts both
predictions, including the stated ranks of the two excluded controls,
so replay fails if either check changes:

| Format | r | k | Baseline corank | Final rank |
| --- | ---: | ---: | ---: | ---: |
| (5,8,8) | 17 | 1 | 8 | 320 |
| (5,10,11) | 23 | 1 | 11 | 550 |
| (6,6,6) | 14 | 2 | 12 | 216 |
| (6,9,13) | 27 | 1 | 13 | 702 |
| (7,7,9) | 21 | 3 | 36 | 441 |
| (7,10,10) | 28 | 3 | 45 | 700 |
| (8,9,12) | 32 | 2 | 30 | 864 |
| (9,9,9) | 30 | 3 | 27 | 729 |

Two excluded controls, \((3,3,3)\) at \(r=4\) and \((3,5,5)\)
at \(r=7\), have the predicted baseline ranks and final ranks 26/27
and 74/75 at both primes. They are kept as controls; a finite rank
failure alone is not a characteristic-zero impossibility proof.
The full record is `CANONICAL_CHECK.json`. These finite results do not
prove the proposed target for all \(q\ge2\) or settle any all-format
remaining problem. The general injectivity in (10) remains unproved.
