# Arithmetic audit of complete large-even coverage and threshold 43

2026-12-07 JST. This is an arithmetic consequence of the previously recorded
actual geometric transfer, including the disjoint-component transfer. The
latter is an explicit dependency and is audited separately. No claim of
Lean acceptance, literature novelty, or resolution of the whole assigned
parent is made.

Sources inspected in full:

- uniform-quota-band/PROOF.md, blob e0dcb111786ec276ae6d090006c1ff9133ed0344;
- asymmetric-quota-bridge/PROOF.md, blob 441e19036c0e8e9aaf81373faa04018be879c618;
- disjoint-component-core/PROOF.md, blob 777db9b002c1699bb7a6da7c90e9f330f6058ab2;
- assigned-short-head-blocks/PROOF.md, blob 8605c6645a94de1502ae405d96b07fd251752e2e.

The first three were read at repository commit
34cb28c2c7df8f5ec1212952f7b5f261f2d2b831.

The arithmetic of their stated threshold \(s\geq100\) was checked directly.
The refinement below lowers the common threshold to \(s\geq43\).

## The conditional geometric conclusion

Assuming the cited actual-factor geometric lemmas, for every integer
\(s\geq43\) and every integer \(m\geq2s\),

\[
\operatorname{grank}_{\mathbb C}(2s,m,m)
=\left\lceil\frac{sm^2}{m+s-1}\right\rceil.
\]

This conclusion uses full tangent certificates in every regime; generic
corank divisibility is unnecessary for this combined result. It also gives
the exact bounded integer witness through the previously proved polynomial
grid argument. The quantified width \(m\) is unrestricted above \(2s\);
the argument is not an extrapolation from a finite scan.

## 1. Exhaustive partition of all widths

Set
\[
d=s-1,\quad N=sd^2,\quad K=\left\lceil\frac{N}{m+d}\right\rceil.
\]
Then \(K\geq1\).

1. \(K\leq\lfloor d/2\rfloor\): the inherited short-head theorem covers
   the entire plateau, for all \(d\geq4\).
2. \(\lceil s/2\rceil\leq K\leq2s\): the asymmetric bridge applies.
3. \(K>2s\): necessarily \(m+d<d^2/2\), so the refined uniform-band
   construction in Section 2 applies.

These ranges have no integer gap, since
\(\lfloor(s-1)/2\rfloor+1=\lceil s/2\rceil\).

In regime 2 the bridge gives a cap
\([n-S]_+\), where
\[
n=(s-K)_+(d^2-K\bmod2),\qquad S=K(m+d)-N.
\]
If this cap is positive, then \(K<s\), \(n=s-K\) is positive even, and
\(0\leq S<n\). At a fixed \(K\), the first width has
\(m+d=\lceil N/K\rceil\); subsequent widths increase \(S\) by \(K\).
Because \(K\geq s-K=n\), only the first width can have a positive cap.
The disjoint-component construction covers precisely these positive-cap
first widths, including \(S=0\). Thus no divisibility rounding is needed
in the complete partition.

## 2. Refined uniform-band construction for all \(s\geq43\)

Use the band construction's notation
\[
e_0=\lfloor K/s\rfloor,\quad j\in\{1,2\},\quad
h=d-e_0+j,\quad k=K-se_0+sj,
\]
where \(j\) makes \(W=m-h\) even and \(j\leq e_0\).
In particular \(K>2s\) ensures \(e_0\geq2\).
Put
\[
e=d-h,\quad H=h-1,\quad Q=h^2-k,\quad A=Q-eW,
\quad S=r(m+d)-sm^2.
\]
Here \(u=k/s\in[j,j+1)\), \(s\leq k<3s\), and
\(sA=k(m-1)-S\).

As in the original proof, \(e_0\leq d/3\); indeed
\[
e_0\leq\frac{d^2}{3d+2}+\frac1{d+1}\leq\frac d3
\quad(d\geq42).
\]
Consequently \(h\geq2d/3+j\), and the actual block-label capacity is
\[
L=h-\lceil d/2\rceil\geq\lfloor d/6\rfloor+j\geq7+j.
\]
Thus \(L\geq8\) for \(j=1\), and \(L\geq9\) for \(j=2\).
Also \(Q>6H\): using \(k<3s\) and \(h\geq2d/3+1\),
\[
Q-6H>
\frac{4d^2}{9}-\frac{17d}{3}-2>0 \quad(d\geq42).
\]
This also proves \(k<h^2\).

Assign balanced core counts \(z_i\in\{j,j+1\}\) summing to \(k\).
The same parity adjustment as in uniform-quota-band gives nonnegative
targets \(R_{ij}\) with parity \(A\), bounded by \(z_iH+1\), and
\[
R_{i0}+R_{i1}\leq2z_iH,\qquad R_{ij}\leq J_i.
\]
Each angle's sum is \(kH-\varepsilon\), where
\(\varepsilon=S\bmod2\). Start
\(D_i=(A-R_{ij})/2\), then increase one demand by \(\lfloor S/2\rfloor\).
Now \(\sum_iD_i=kW/2\). Increasing a demand only reduces the actual
residual, so it preserves the core conditions.

### Demand lower bounds without the old constant 100

The following bound holds for every pair:
\[
A-z_iH\geq uW-H-S/s\geq m-2h+1-S/s.
\]
Since
\(e_0>d^2/(m+d)-1\), we have
\(h<d-d^2/(m+d)+3\). Therefore
\[
A-z_iH>
f(m):=m-2d+\frac{2d^2}{m+d}-5-\frac{m+d}{s}.
\]
For integer \(m\geq2s\), the increment of \(f\) is positive, because
\[
f(m+1)-f(m)
=1-\frac{2d^2}{(m+d)(m+d+1)}-\frac1s
>\frac79-\frac1s>0.
\]
At \(m=2s\),
\[
f(2s)=\frac{2d^2}{3d+2}-6+\frac1s
>\frac{2d}{3}-\frac{58}{9}\geq\frac{194}{9}>21.
\]
Thus every initial demand is at least 11.

If \(j=1\) and \(u>3/2\), a stronger bound gives \(D_i\geq15\).
For \(m<3s\), the elementary estimate
\(e_0\geq s/4-2\) gives \(h\leq3s/4+2\), and hence
\[
A-z_iH>
\frac32m-\frac52h+1-\frac{m+d}{s}
\geq\frac{9s}{8}-7+\frac1s>29.
\]
For \(m\geq3s\), use \(h\leq s-1\) to obtain the still stronger
lower bound \(2s-\tfrac12+\tfrac1s\).

If \(j=2\), \(u\geq2\), so
\[
A-z_iH\geq2W-H-S/s
>2m-3h+1-\frac{m+d}{s}>s+1.
\]
To spell out the last bound, for \(2s\leq m<3s\) use
\(h\leq3s/4+3\). The expression is at least
\(7s/4-11+1/s>s+1\) at the smallest \(m=2s\), and increases with \(m\).
For \(m\geq3s\), use \(h\leq s-1\); its value at \(m=3s\) is at least
\(3s+1/s>s+1\), and again increases with \(m\).
The initial integer demands are therefore at least 22 for \(s\geq43\).

### Width-three choices adapted to the demand range

As before choose \(q_3=1\) or 2 to make
\[
q_2=(W-6q_3)/4,\qquad W=4q_2+6q_3.
\]
For each demand let its lower \(y_i\) be \(D_i\bmod2\).
Its upper \(y_i\) is \(c+((D_i-c)\bmod2)\), with
\[
c=
\begin{cases}
\lceil3q_3/2\rceil,&j=1,\ u\leq3/2,\\
2q_3,&j=1,\ u>3/2,\\
3q_3,&j=2.
\end{cases}
\]
The lower total is at most \(s\leq q_3k\). The upper total is at least
\(cs\geq q_3k\), with strict inequality except possibly at the branch
boundary. The total has the required parity because
\(\sum D_i=kW/2\) and \(W/2-q_3=2(q_2+q_3)\).
Filling the intervals in steps of two therefore gives
\(\sum y_i=q_3k\).

These choices have \(D_i\geq3y_i\):

- In the low-\(u\) first branch, \(D_i\geq11\). For \(q_3=2\), odd
  demands have \(y_i\leq3\), while even demands are at least 12 and have
  \(y_i\leq4\). For \(q_3=1\), \(y_i\leq3\).
- The second branch has \(y_i\leq5\), and \(D_i\geq15\).
- The third branch has \(y_i\leq7\), and \(D_i\geq22\).

Thus \(x_i=(D_i-3y_i)/2\) is a nonnegative integer, and
\(\sum x_i=q_2k\). Also \(y_i\leq7\leq q_3L\).

### Individual width-two capacities

The old proof used the unnecessarily coarse bound \(x_i<9m/8\).
Using \(z_i\geq j\), the original target lower bound
\(R_{ij}\geq jH-1\), and the possible added shortage, gives instead
\[
x_i<
\frac{(j+2)m+d-jH-j}{4}
\leq
\begin{cases}
3m/4+d/12-1/4,&j=1,\\
m-d/12-1,&j=2.
\end{cases}
\]

For \(m<3s\), \(h\leq3s/4+j+1\), so
\[
q_2\geq\frac{m-3s/4-j-13}{4}.
\]
Multiplying by \(L\geq8\) or 9 shows \(q_2L\) exceeds the corresponding
upper bound on \(x_i\). The differences, evaluated at the smallest
\(m=2s\), are at least
\[
\frac{11s}{12}-\frac{83}{3}>0 \quad(j=1),\qquad
\frac{43s}{48}-\frac{209}{6}>0 \quad(j=2)
\]
for \(s\geq43\).

For \(m\geq3s\), use \(h\leq s-1\) and
\(q_2\geq(m-s-11)/4\). At \(m=3s\), the corresponding differences are
at least
\[
\frac{5s-65}{3}>0 \quad(j=1),\qquad
\frac{19s}{12}-\frac{155}{6}>0 \quad(j=2).
\]
All four differences increase with \(m\). Thus every individual
width-two quota fits, and the original cyclic packing and geometric
transfer apply unchanged.

## 3. The bridge already works at \(s\geq43\)

No modification to the asymmetric bridge's choices is required.
In its range \(d^2/2\leq m+d<3d^2\), the proof uses
\[
W_j\geq d^2/5,\quad q_{2j}\geq d^2/11,\quad
L=\lfloor d/2\rfloor\geq21.
\]
The first two estimates hold already for \(d\geq23\).
Hence \(q_{2j}L\geq21d^2/11>3d^2/2\), which is the required demand
capacity. Its lower demand estimate
\((d^2-4d-3)/2-1>21\), the core bound \(A\geq4(d-1)\), and all
nonnegativity estimates hold for \(d\geq42\).
Every parity and total-capacity argument is independent of the constant
100. The exact cap remains \([n-S]_+\).

## 4. Disjoint-component arithmetic already works at \(s\geq43\)

Here \(n=s-k\geq2\) is even and \(k=d+1-n\).
The decisive width comparison is the exact identity
\[
\begin{aligned}
k(W-A-s)
&=nd^2-(2d+n)k+S\\
&=(n-2)(d^2+d)+n^2-n+S>0.
\end{aligned}
\]
Thus \(W-A>s\geq43>19\), so
\[
2q_2=W_j-3q_3\geq(W-1)/2-9>A/2.
\]
Every double component's width-two token total is less than \(A/2\),
and its width-three total is less than \(2q_3\).

At \(d\geq42\), splitting an even component target into two positive
odd residuals leaves each at least 19 before the shortage adjustment,
and at least 17 afterwards. Thus all remain positive.
The demand lower bound is far greater than 21, and \(L\geq21\geq3\).
All other estimates in the original proof are unchanged.

For completeness, the whole-slot packing claim is valid: a component with
total \(T<2q\) distributed cyclically has only occupancies 0/1, or 1/2.
If a 2 occurs, at least one 1 occurs. Consequently every integer subtotal
from 0 to \(T\) is a subset sum of these occupancies: take as many 2s as
possible, then 1s. Assign those entire slots to one member and the
remaining slots to the other. This preserves the block total \(k\),
realizes both member quotas, and keeps their positive supports disjoint.

## 5. Independent check of the inherited entire-plateau tail

The needed inherited result is the short-head theorem for every
\(1\leq K\leq\lfloor d/2\rfloor\), \(d\geq4\), and every width in its
plateau. Its arithmetic is as follows; its Segre-section and pooled-core
geometric lemmas remain explicit prior dependencies.

At the first width set
\[
m_0=\lceil sd^2/K\rceil-d,\quad W=m_0-d,\quad
Q=d^2-K=2Kb+R,\quad0\leq R<2K,\quad n=2s.
\]
Then
\[
q=W-nb=\lceil sR/K\rceil-d+1,\qquad
nQ-2KW=2K(d-1)-2S\leq2K(d-1),
\]
where \(S=K(m_0+d)-sd^2\in[0,K-1]\).
Also \(b\geq d-1\geq3\).

If \(q\leq0\), use \(-q\) ordinary blocks of width \(b-1\) and
\(n+q\) blocks of width \(b\). Here \(-q\leq d-1<n\), and all widths
are at least 2. If any shortened block is present then \(R<K\), so
its residual is at most \(3K-1\leq2d-3\); unshortened blocks have
residual \(R\). The total residual is exactly
\(nR-2Kq=2K(d-1)-2S\), within the pooled core budget.

If \(q>0\), then \(R\geq K\). To check this nontrivial integer step,
\(R\leq K-1\) and \(2K\leq d\) would give
\[
sR/K\leq s-s/K< s-2=d-1,
\]
contradicting \(q>0\). Consequently \(2\leq q\leq s\).
Moreover \(q\leq b\): if \(2K\leq d-2\), then \(b\geq s\);
if \(2K=d\), then \(b=d-1,R=K,q=2\);
if \(2K=d-1\), then \(d\geq5,b=d,R=K+1,q=5\).
Thus \(2Kq\leq Q\).

Use \(n\) ordinary blocks of width \(b\), together with one extra block
of width \(q\). Their common ordinary residual \(R\) satisfies
\[
R<2K,\quad 2R\leq2K(d-1),\quad
nR\leq2K(d-1)+2Kq.
\]
These are exactly the hypotheses of the source's pooled-extra-block
geometric lemma, and \(R\leq2d-3\) also fits its ordinary Segre-section
construction.

Finally, increasing \(m\) within the same \(K\)-plateau only adds width
to an ordinary scalar block. The source's prescribed-kernel construction
allows this without changing its residual kernel. The number of added pure
points is exactly \(s\) per added width, consistent with
\(r=s(m-d)+K\). For \(K=1\) the plateau is infinite, and this same argument
handles its entire unbounded tail. Thus no finite verification of a last
width, and no generic-corank divisibility, is being substituted for the
tail proof.

The source also covers a small part of the preceding plateau
\(K=\lfloor d/2\rfloor+1\), giving the explicit continuous tail
\[
M(d)=
\begin{cases}
2d^2+d-4,&d\text{ even},\\
2d^2+d-2,&d\text{ odd}.
\end{cases}
\]
Its arithmetic checks directly. For even \(d=2v\), use two scalar blocks
of width \(d-2\) and \(2d\) blocks of width \(d-1\). Their total width is
\(M(d)-d=2d^2-4\); the residuals are \(3v-1\) twice and \(v-1\)
\(2d\) times, with sum \(2(v+1)(d-1)\) and maximum at most \(2d-3\).
For odd \(d=2v+1\), use all \(2(d+1)\) blocks of width \(d-1\).
Their total width is \(M(d)-d=2d^2-2\), each residual is \(v\), and
their sum is \(2(v+1)(d-1)\).
In both cases the chosen first width lies in the stated \(K\)-plateau;
enlarging its scalar block covers the rest, after which the preceding
entire-plateau argument applies.

## 6. A finite remaining set for the even-axis part

Within the range \(a=2s\geq10\), the result above and the inherited
continuous tail reduce all remaining even-axis work to the explicit
finite set
\[
5\leq s\leq42,\qquad 2s\leq m<M(s-1).
\]
Its largest possible width is \(3400\), at \(s=42\).
It contains \(46{,}569\) formats before removing any already proved by
other prior results, since their number is exactly
\[
\sum_{d=4}^{41}\bigl(2d^2-d-5-(-1)^d\bigr)=46{,}569.
\]
This is a finite *remaining superset*, not a count
of unresolved or newly solved formats. The finiteness follows from the
uniform proofs, not from a numerical cutoff placed on an unbounded
quantity. No finite rank calculation for these formats is claimed here.

## Limits

The source's conclusion for \(s\geq100\) passes this independent arithmetic
audit; the refined construction proves the stronger threshold 43,
conditional on the same geometric lemmas. It does not address all even
axes \(s<43\), any arbitrary odd axis, or arbitrary rectangular formats.
The validity of the new disjoint-component actual-factor transfer is
separate from the arithmetic reviewed here.

## Executed arithmetic checks

The independent standard-library script uniform_43.py constructed explicit
integer quotas for every width of the finite band at \(s=43,44,\ldots,48\),
covering all six residues of \(d\bmod6\) and both parities. All 5,141
certificates satisfy the original local cap formula with total cap zero.
All three refined demand branches and both values \(q_3=1,2\) occur.
These are boundary regression checks of the written infinite proof, not a
finite-to-infinite inference. The script does not calculate new Jacobians
or verify Lean declarations.
