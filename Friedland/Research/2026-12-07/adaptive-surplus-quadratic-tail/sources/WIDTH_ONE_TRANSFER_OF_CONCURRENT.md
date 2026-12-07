# Exact width-one transfer of the concurrent odd-square theorem

2026-12-07 JST. Independent arithmetic audit. The conclusions below use the
actual-factor geometric theorems cited in Section 1. No new geometric rank
test or parameter scan is used here. This note is separate from the previously
frozen arithmetic files and their manifest.

## 1. Definitions and proof dependencies

Let

\[
a=2s+1\ge7,\qquad m\ge a,\qquad
c=a-2=2s-1,\qquad P=ac^2,\qquad d=2m+c,
\]

\[
R_a(m)=\left\lceil\frac{am^2}{2m+c}\right\rceil,
\qquad r=R_a(m),\qquad \sigma=rd-am^2.
\tag{1}
\]

Thus \(0\le\sigma<d\). Write \(\operatorname{Spans}(a,m,r)\) for
surjectivity of the original three-arm tangent map at an actual system of
\(r\) rank-one points in format \((a,m,m)\).

The geometric inputs, proved and independently reviewed elsewhere in this
bundle, are:

1. `../geometry/WIDTH_ONE_BORDER_AND_BOTH_ODD_TAILS.md`: from
   \(\operatorname{Spans}(a,m,r)\), width one is filled using \(s+1\)
   additional points when
   \(r\ge s(m-\lfloor s/2\rfloor)\). This is a sufficient capacity condition.
2. `../concurrent/PROOF.md`, pinned source Git blob
   `5447854ed664471ce6670d11c185635e3070a4a4`: for
   \(m=s+2q\), \(r=aq+k\), \(1\le k\le s\),
   \(\tau=4k-a\ge1\), and \(10k\le3a-1\), the actual generic conormal
   dimension is \([Z_k-\tau q]_+\), where
   \(Z_k=as^2-k(4s-1)\). In particular it is zero at the critical count
   whenever these inequalities hold.
3. The universal width-two border, saved in
   `../literature/dependencies/UNIVERSAL_WIDTH_TWO_BORDER.md`, Git blob
   `8a13ad2749218954d25d2368d71983664490c57e`, supplies width-two growth by
   \(a\) points at every critical old width in the present range.
4. The odd perfect-grid seed has width
   \[
   M(a)=\frac{P-c}{2}=(2s-1)(2s^2-1).
   \tag{2}
   \]
   It is inherited from Git blob
   `903041c9b891409b5763a54354e3908e60b0d61e`, saved as
   `../geometry/deps/UNIFORM_ODD_GRID_SOURCE.md`. The width-one note in item 1 proves
   the complete both-parity tail \(m\ge M(a)\).

This audit proves the exact arithmetic needed to combine these results.
It makes no claim of kernel-checked geometric formalization.

## 2. The exact ceiling condition for width one

Polynomial division gives

\[
f(m):=\frac{am^2}{d}
=\frac{am}{2}-\frac{ac}{4}+\frac{P}{4d},
\qquad
f(m+1)-f(m)=\frac a2-\frac{P}{2d(d+2)}.
\tag{3}
\]

The proposed count \(r+s+1\) is always at least \(R_a(m+1)\). Its new
slack is exactly

\[
\sigma'=(r+s+1)(d+2)-a(m+1)^2
=\sigma+2r-2sm+as.
\tag{4}
\]

It is the critical count precisely when \(\sigma'<d+2\), equivalently

\[
\boxed{\quad
\frac{\sigma}{d}<\frac12-\frac{P}{2d(d+2)}.
\quad}
\tag{5}
\]

The inequality is strict. Merely having enough old points to fill the
border does not imply this ceiling identity.

## 3. Specialization to the concurrent theorem

Put

\[
m=s+2q,\qquad E=4s-1=2a-3,\qquad
k(q)=\left\lceil\frac{a(s^2+q)}{4q+E}\right\rceil,
\]

\[
r=aq+k,\qquad \tau=4k-a,\qquad Z_k=as^2-kE.
\tag{6}
\]

Here \(d=4q+E\), and direct multiplication gives

\[
\sigma=\tau q-Z_k,
\qquad
\sigma'=\sigma+2q+2k+s.
\tag{7}
\]

Consequently the width-one count is critical if and only if

\[
\boxed{\quad
\sigma\le2q+3s-2k
\quad\Longleftrightarrow\quad
(\tau-2)q\le Z_k+3s-2k.
\quad}
\tag{8}
\]

### The geometric capacity is automatic

Assume the concurrent full-span hypotheses, in particular
\(1\le k\le s\), \(\tau>0\), and \(q\tau\ge Z_k\). The identity

\[
Z_k-\tau(s^2-k)=(s-k)(4s^2+2s-4k)\ge0
\tag{9}
\]

implies \(q+k\ge s^2\). Therefore

\[
\begin{aligned}
r-s(m-\lfloor s/2\rfloor)
&=q+k-s^2+s\lfloor s/2\rfloor\ge0.
\end{aligned}
\tag{10}
\]

There is no additional capacity restriction in this range: (8) is the
remaining arithmetic condition for the stated width-one theorem to reach
the exact next critical count.

### The failed condition costs exactly one point

Equation (9) gives \(q\ge s^2-s\), hence
\(d\ge4s^2-1\) and \(d(d+2)>P\). By (3),
\(s<f(m+1)-f(m)<s+1/2\). Thus

\[
R_a(m+1)-R_a(m)\in\{s,s+1\}.
\tag{11}
\]

When (8) fails, width-one growth by \(s+1\) points is exactly one point
above critical. Replacing \(s+1\) by \(s\) in a border construction that
keeps all old points supported on the old long spaces is impossible by
dimension count: the border has \(a(2m+1)\) coordinates, the old points
contribute at most \(2r\) projected arm dimensions, and \(s\) new points
contribute at most \(s(d+2)\). The remaining deficit equals

\[
a(2m+1)-2r-s(d+2)=2q+3s+1-2k>0.
\tag{12}
\]

This limits this particular old-subspace border method. It is not a
generic-rank defect, and does not forbid a different global construction.

## 4. Exact intervals for a varying critical correction

Let \(k_0=\lceil a/4\rceil\). The rational expression in (6) decreases
strictly to \(a/4\). For \(k>k_0\), write \(\tau=4k-a\); then

\[
k(q)=k
\quad\Longleftrightarrow\quad
\left\lceil\frac{Z_k}{\tau}\right\rceil
\le q\le
\left\lceil\frac{Z_k+E}{\tau-4}\right\rceil-1.
\tag{13}
\]

Here \(\tau\ge5\), so transfer succeeds precisely in the portion of this
interval satisfying

\[
q\le\left\lfloor\frac{Z_k+3s-2k}{\tau-2}\right\rfloor.
\tag{14}
\]

For the minimal correction \(k_0\), the interval has no upper endpoint:

\[
q\ge\left\lceil\frac{Z_0}{\tau_0}\right\rceil,
\qquad Z_0=as^2-k_0E,\qquad\tau_0=4k_0-a.
\tag{15}
\]

If \(a\equiv3\pmod4\), then \(s\) is odd and \(\tau_0=1\). Condition
(8) holds throughout (15), but (15) begins at \(q=Z_0\), a cubic threshold.
Indeed \(s+2Z_0=M(a)\). If \(a\equiv1\pmod4\), then \(s\) is even and
\(\tau_0=3\); condition (8) is instead

\[
q\le T:=Z_0+3s-2k_0.
\tag{16}
\]

These exact intervals distinguish the ceiling restriction from the
concurrent theorem's geometric bound \(k\le K=\lfloor(3a-1)/10\rfloor\).
That theorem proves one entire width parity from
\(q\ge\lceil Z_K/(4K-a)\rceil\), whose onset is quadratic. Equations
(13)--(16) do not automatically convert that statement into a quadratic
tail for both parities.

## 5. A uniform improved both-parity tail when a is 1 modulo 4

**Theorem.** For every \(a\equiv1\pmod4\), \(a\ge17\), define

\[
s=\frac{a-1}{2},\qquad k_0=\frac{a+3}{4},\qquad
Z_0=as^2-k_0(4s-1),\qquad
B(a)=s+2\left\lceil\frac{Z_0}{3}\right\rceil.
\tag{17}
\]

Then the cited actual-factor theorems imply
\(\operatorname{Spans}(a,m,R_a(m))\) for **every integer \(m\ge B(a)\)**.

Proof. We have \(k_0\le s\) and
\(10k_0\le3a-1\) exactly when \(a\ge17\) in this residue class.
The concurrent theorem with \(\tau_0=3\) proves every even width
\(m=s+2q\) with \(q\ge\lceil Z_0/3\rceil\). By (10), width-one capacity
holds at each such width. Equations (8) and (16) transfer to every next
odd width through \(q=T\). Direct expansion of (2) gives the exact identity

\[
\frac{M(a)-s-1}{2}=Z_0+3s-2k_0+1=T+1.
\tag{18}
\]

Thus the transfer ends at odd width \(M(a)-2\), and the inherited odd-grid
tail starts at the very next odd width \(M(a)\). There is no parity gap.
The starting range satisfies \(m\ge a\): for example (9) gives
\(q+k_0\ge s^2\), more than the required bound when \(s\ge8\).

An equivalent formula, obtained by substituting (17), is

\[
B(a)=2\left\lceil\frac{P-3c}{12}\right\rceil.
\tag{19}
\]

It is also the first even width at which the critical correction has
reached its permanent value. In particular

\[
B(a)\sim\frac{a^3}{6},\qquad M(a)\sim\frac{a^3}{2}.
\tag{20}
\]

This improves the cubic coefficient for both parities. It is **not a
quadratic both-parity theorem**. For \(a=17\), the exact values are
\(s=8,k_0=5,Z_0=933,q_0=311,B=630,T=947,M=1905\).

## 6. Why the same transfer does not give a quadratic both-parity tail

The obstruction can be exhibited uniformly for \(a\equiv3\pmod4\).
Write \(a=4u+3\), \(s=2u+1\), \(k_0=u+1\). For \(u\ge6\), the next
correction \(k_1=k_0+1\) satisfies the concurrent inequality
\(10k_1\le3a-1\). It has \(\tau_1=5\) and \(Z_1=Z_0-E\). Its exact
critical interval is

\[
\left\lceil\frac{Z_1}{5}\right\rceil\le q\le Z_0-1,
\tag{21}
\]

whereas the successful width-one portion is bounded above by

\[
q\le\left\lfloor\frac{Z_1+3s-2k_1}{3}\right\rfloor.
\tag{22}
\]

At \(q=Z_0-1\), the old width is \(M(a)-2\) and the slack is
\(\sigma=d-1\), so (5) fails. This failure occurs despite the concurrent
theorem proving full span at that old critical width and despite the
width-one capacity holding.

Nor can earlier successful transfers and width-two growth remove all
these failures without a further opposite-parity seed. To see this, let

\[
L_{\rm even}=2\left\lceil\frac{P-3c}{12}\right\rceil.
\]

For every even target width \(m'\ge L_{\rm even}\), its critical count is
already on its final linear progression, as shown in Section 7. In the
interval \(L_{\rm even}\le m'\le M(a)-1\), the preceding odd width is
less than \(M(a)\), so its correction is at least \(k_0+1\). Adding
\(s+1\) points produces a correction at least one above the final even
critical correction. Consequently none of these even widths is supplied
at critical count by width one from its predecessor. At
\(L_{\rm even}\), the even correction has just decreased; width-two
growth from a smaller even width preserves the previous correction and
cannot supply that new critical seed either. Since
\(L_{\rm even}\sim a^3/6\), these two propagation rules alone do not
establish a quadratic both-parity tail for this infinite residue class.

This is a limitation of this combination of sufficient constructions,
not a counterexample to the expected generic rank. For illustration of
the exact formulas, \(a=27\) gives
\(Z_0=4206,Z_1=4155\); the correction-eight interval is
\(831\le q\le4205\), but width-one transfer succeeds only through
\(q=1392\). The first missing final-even-progression seed is width
\(2800\), while \(M(27)=8425\).

## 7. A general bridge from a permanent even-parity seed

For any odd \(a\), the integer \(J=(ac+1)/4\) is defined because
\(ac\equiv3\pmod4\). At an even width \(m\), equation (3) gives

\[
R_a(m)=\frac{am}{2}-J+
\left\lceil\frac14+\frac{P}{4d}\right\rceil.
\tag{23}
\]

Hence the final even progression begins precisely when \(3d\ge P\),
and there

\[
R_a(m)=\frac{am}{2}-J+1.
\tag{24}
\]

For its next odd width, the candidate \(R_a(m)+s+1\) is critical if and
only if

\[
d+2<P\le5(d+2).
\tag{25}
\]

The upper inequality is automatic in this progression because
\(P\le3d\). The lower inequality is equivalent to
\(m<M(a)-1\). Thus every even width on this final progression, up to
and including \(M(a)-3\), transfers exactly to the next odd width.

Suppose an actual full-span seed is known at an even width \(L\ge a\)
with \(3(2L+c)\ge P\), and its width-one capacity holds. Width-two
growth proves every later even width at the critical count. Its
width-one capacity gap increases by exactly one at each width-two step,
so it remains valid. Equations (25) and (2) then prove all odd widths
from \(L+1\) through \(M(a)-2\), followed by the inherited odd-grid
tail. Therefore **every width \(m\ge L\)** is proved. If \(L\ge M(a)\),
the inherited both-parity tail already gives the conclusion.

### Saved-certificate refinements

These consequences use already saved proofs and certificates; this note
does not request or perform new geometric tests.

| First dimension | Even seed \((L,R_a(L))\) | Initial width-one capacity gap | Exact odd bridge | Inherited odd-grid start |
|---:|---:|---:|---|---:|
| 9 | \((70,300)\) | \(300-4(70-2)=28\) | 71 through 215 | 217 |
| 11 | \((144,768)\) | \(768-5(144-2)=58\) | 145 through 439 | 441 |
| 13 | \((758,4892)\) | \(4892-6(758-3)=362\) | 759 through 779 | 781 |

For \(a=9\), the source is
`../schur_checks/a9_nu1_p1009_coordinate.json`, with
\(h=4,k=3,Z=99,q=33\), and the independently audited construction in
`THREE_ROW_TORUS_STACKING.md`. Its SHA256 is
`c4f435dcc1529fe666cb3af09476036e01bf1c61588cdd75666e273389e6d15c`.
The later `../nine_closure/PROOF.md` proves the stronger complete range
\(m\ge9\) using further finite seeds.

For \(a=11\), the source is
`../schur_checks/a11_nu3_p1009_generic.json`, already saved with
\(h=6,k=9,Z=207,q=69\). It gives \(L=144\), \(r=11\cdot69+9=768\).
Here \(P=891\) and \(3(2L+9)=891\), so this seed begins exactly at
the permanent even progression. At \(m=144+2j\), the old slack is
\(3j\); after adding six points it is \(151+5j\), with new denominator
\(299+4j\). The ceiling condition is exactly \(j\le147\), giving the
displayed odd bridge and proving both parities for every \(m\ge144\).

For \(a=13\),
`../geometry/NU1_SCHUR_FAMILY_SPAN.md` proves the safe single-row-family
bound \(q\ge Z=376\) for \(h=6,k=4,\tau=3\). It supplies
\(L=6+2\cdot376=758\), \(r=13\cdot376+4=4892\). Here
\(3(2L+11)>P=1573\), and (16) gives \(q\le386\), followed immediately
by the odd grid at \(q=387\), width 781. Thus all widths \(m\ge758\)
are proved. The optimal-count onset \(q=\lceil376/3\rceil=126\) is
not supplied for \(a=13\) by the concurrent theorem: its condition
\(10k\le3a-1\) fails at \(k=4\).

## 8. Audit conclusion and scope

The exact width-one condition is (8), and its capacity is automatic in
the concurrent full-span range. This yields the uniform both-parity
bound (17) for \(a\equiv1\pmod4\), \(a\ge17\), and the saved-seed
refinements in Section 7. The improved uniform bound has cubic growth.
The concurrent theorem independently supplies a quadratic onset for
one parity; the ceiling obstruction in Section 6 prevents declaring a
quadratic bound for both parities from these propagation rules alone.
All statements beyond a single finite seed use the explicit interval
inequalities and infinite induction above, not extrapolation from tests.
