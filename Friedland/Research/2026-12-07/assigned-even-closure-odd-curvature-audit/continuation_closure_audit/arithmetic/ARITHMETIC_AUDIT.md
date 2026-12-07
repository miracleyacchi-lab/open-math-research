# Independent arithmetic audit of all-even square closure

2026-12-07. This is a paper-level and exact-integer audit. It independently
checks the finite reduction, all successful quota certificates and all
disjoint schedules in the pinned producer. It does not replace the
separate actual-factor geometry audit or the separate original-Jacobian
replays. It makes no original-parent Lean or official-acceptance claim.

## 1. Exact sources and scope

Repository: miracleyacchi-lab/open-math-research.
Source commit: ed3741841196fa3acf1520eb2624d465b0ca8a50.

| Source under Friedland/Research/2026-12-07/all-even-square-closure/ | Git blob |
|---|---|
| PROOF.md | 5a81d4f1c6a49d73b5668778cf39a07e58fdc14a |
| scan.py | 99cb8a04c9cf8cc05f1cfeff6ec301e9b2888427 |
| disjoint.py | ed247acfc8056218a8472a6eeeb367472be47e43 |
| uncovered.json | 0febf0343e29417c91187de23b282ae3782a31a5 |

All ten files in the supplied SOURCES.json were independently checked
using Git's exact SHA-1 blob framing, rather than trusting their filenames.
The byte lengths, Git blobs and SHA-256 hashes are in source_integrity.json.

The unmodified scan was executed first. A second execution instruments only
the successful GUC return to expose its certificate to a separate validator.
The producer's search algorithm is therefore reused, while every accepted
certificate is checked from independently reconstructed geometric inputs.
Every disjoint certificate is additionally expanded into all actual head
blocks and checked, a step the original scan with full=False did not run.

The scripts and checks establish sufficient certificates. Rejection by
the menu is never treated as a generic tensor-rank obstruction.

Both executions completed successfully. The unmodified source replay
took 31.245 seconds, and the independent certificate audit with full
disjoint packing took 134.952 seconds.

| Exact finite range | Widths below the tail | Anchors | Pure | Disjoint | GUC | Literal obligations |
|---|---:|---:|---:|---:|---:|---:|
| \(5\le s\le99\) | 631,749 | 90,343 | 1,427 | 498 | 88,405 | 13 |
| \(5\le s\le42\) | 46,569 | 9,308 | 334 | 96 | 8,865 | 13 |

The remaining 541,406 widths in the full range, or 37,261 in the reduced
range, follow by the checked parity induction. The source's optional
short-block branch was never needed by these finite anchors.
All 498 disjoint certificates were explicitly expanded into 1,854,563
head blocks, with 81,245,805 positive pair/block entries; every entry and
component constraint passed. Every one of the 88,405 GUC certificates
passed the separately reconstructed residual cuts and capacity checks.
The exact 13-case remainder agrees byte-for-byte as parsed integers with
the pinned source fixture.

The validated certificate stream has SHA-256
b74a66be43205af83b7c4de1ae2ed555c748e55e499a8a80ae05bb097bc2c7f7.
The checker is deterministic and regenerates that stream from the pinned
source; the large stream itself need not be stored.

## 2. Finite reduction and parity induction

Let \(a=2s\), \(d=s-1\), and

\[
R_s(m)=\left\lceil\frac{s m^2}{m+d}\right\rceil.
\]

Polynomial division gives the exact identity

\[
R_s(m)=s(m-d)+K_s(m),\qquad
K_s(m)=\left\lceil\frac{s d^2}{m+d}\right\rceil.
\]

The correction \(K_s\) is a nonincreasing integer function of \(m\).
Consequently

\[
R_s(m)\le R_s(m-2)+2s.
\]

For any \(m\ge2s+2\), equality allows the universal width-two border to
propagate a certificate at \(m-2\) to the exact critical count at \(m\).
Indeed the old rank satisfies

\[
R_s(m-2)\ge s((m-2)-d),
\]

which is precisely the even-axis lower point budget of that border
theorem. The old width is at least \(2s\), so its format hypothesis also
holds. A strict inequality is an anchor; the two initial widths \(2s\)
and \(2s+1\) are anchors independently of this comparison. Strong induction
on each parity proves the entire finite interval from those anchors.
No point count larger than the required critical count is substituted.

For \(s\ge5\), the previously audited short-head tail starts at

\[
T(s)=2d^2+d-
\begin{cases}
4,&d\text{ even},\\
2,&d\text{ odd}.
\end{cases}
\]

Its proof covers every \(m\ge T(s)\), including the first endpoint.
Thus only \(2s\le m<T(s)\) need the finite induction. There is no
boundary gap between the finite interval and the tail. The tail's
entire-plateau argument, including its unbounded \(K=1\) plateau and its
preceding endpoint, was independently audited in EVEN_THRESHOLD_43.md.

The width count for one \(s\) is

\[
T(s)-2s=2d^2-d-5-(-1)^d.
\]

Summing this elementary expression gives 631,749 widths for
\(5\le s\le99\), and 46,569 widths for \(5\le s\le42\).
The latter suffices when combined with the independently proved
\(s\ge43\) theorem. This smaller threshold does not alter any small
certificate or introduce a new geometric construction.

The independent checker visits every width, recomputes \(R_s\) from
the original \(a m^2/(a+2m-2)\) expression, verifies the polynomial
division identity, and checks that every propagated width has an
already encountered predecessor of the same parity. The 13 literal
anchors are retained as explicit finite obligations; their rank
certificates are checked separately by the root audit.

The source's extra small axes are consistent with the same induction:
\(a=6\) has correction \(\lceil12/(m+2)\rceil\), so its anchors are
exactly \(m=6,7,10,11\). For \(a=4\), \(R(m)=2m-1\) for all \(m\ge4\),
so the two parity seeds suffice. The \(a=8\) anchors are
\(8,9,10,15,16,33,34\). Their direct rank certificates are outside this
arithmetic audit and were independently replayed by the root.

## 3. Pure-point certificates

When \(R_s(m)\) is divisible by \(s\), the producer sets

\[
h=m-R_s(m)/s,\quad W=m-h,\quad e=d-h.
\]

It accepts only \(0\le h\le d\) and \(h^2\le eW\).
Thus \(R_s(m)=sW\), there are no mixed core points, and the stated pure
strip theorem has at least \(h^2\) common evaluation slots on the
\(h\)-by-\(h\) core. The validator independently verifies all these
identities and inequalities.

The possible endpoint \(h=0\) is mathematically harmless: the core and
strips are empty, and the pure head argument alone kills the conormal.
The geometric reviewer checked this endpoint explicitly. No positive
quota-capacity hypothesis \(L\ge1\) is needed for this pure branch.

## 4. Exact width-two/width-three arithmetic

For a scalar angle, choose \(w=2q_2+3q_3\) with \(q_2,q_3\ge0\).
The quota equation is

\[
D_i=2x_i+3y_i,\qquad
0\le x_i\le q_2L,\quad 0\le y_i\le q_3L.
\]

Eliminating \(x_i\) shows that \(y_i\equiv D_i\pmod2\) and

\[
\max\left(0,\left\lceil\frac{D_i-2q_2L}{3}\right\rceil\right)
\le y_i\le
\min\left(q_3L,\left\lfloor\frac{D_i}{3}\right\rfloor\right).
\]

After adjusting the endpoints to the required parity, these are finite
integer intervals with step two. The aggregate caps are equivalent to

\[
\left\lceil\frac{\sum_iD_i-2q_2k}{3}\right\rceil
\le \sum_i y_i\le q_3k.
\]

The attainable sums contain every integer of the appropriate parity
between the sums of the local endpoints. The producer's greedy filling
is therefore exact for each chosen \((q_2,q_3)\): its available increments
and its remaining total are both even. It cannot skip a parity-compatible
sum inside the interval. Setting \(x_i=(D_i-3y_i)/2\) then gives the
claimed nonnegative quotas and aggregate caps.

The finite menu restricts \(q_3\le12\). That is a sufficient search
restriction only. It cannot produce a false positive because all literal
quota equations and caps are subsequently checked. The cases \(q_2=0\)
or \(q_3=0\) are included correctly: the corresponding quotas are forced
to zero by their zero caps.

Increasing a demand \(D_i\) reduces the actual scalar residual, since
that residual is \([A-2D_i]_+\). The optional absorption of unused
capacity is therefore safe. It is not used to manufacture additional
core rank. Each enlarged demand is passed through the same exact coin
feasibility test, and the final residual is recomputed from the resulting
quotas.

### From aggregate quotas to actual blocks

For either block size and either scalar angle, let \(q>0\) be the number
of blocks and \(T_i\) the total quota of pair \(i\). The checked conditions
are \(T_i\le qL\) and \(\sum_iT_i\le qk\).
Concatenate all pair tokens on \(q\) cyclic slots. Each pair occupies
any given slot at most \(\lceil T_i/q\rceil\le L\) times, and the
total on any slot is at most
\(\lceil\sum_iT_i/q\rceil\le k\).
This proves that the aggregate conditions are sufficient for actual
per-block quotas. Separate block lists handle the two sizes and two
angles. If \(q=0\), all corresponding quotas vanish and no packing
is required. Thus there is no omitted matching or bin-packing hypothesis.

## 5. Every successful asymmetric GUC certificate

For each success the validator reconstructs, from \(s,m,h\), rather than
trusting the producer's intermediate variables,

\[
\begin{gathered}
W=m-h,\quad k=R_s(m)-sW,\quad e=d-h,\quad Q=h^2-k,\\
L=\min\left(h,k,\left\lfloor\frac{d-2e}{2}\right\rfloor\right),\\
U=Q-eF,\qquad A_j=U-2e w_j.
\end{gathered}
\]

It verifies \(1\le h\le d\), \(1\le k\le h^2\), \(L\ge1\),
\(F=0\) or \(F\ge2\), \(U>0\), \(w_j\ge2\), and
\(F+w_0+w_1=W\). In particular \(2e+2L\le d\), so the actual
per-block strip count never exceeds its allowed capacity.
It also checks integer owners \(z_i\ge0\) with \(\sum_i z_i\le k\).

For both scalar angles it recomputes

\[
R_{ij}=[A_j-4x_{ij}-6y_{ij}]_+
\]

from the final quotas, after any demand absorption. It then independently
computes the exact geometric cuts

\[
M_z=
\begin{cases}
0,&z=0,\\
\min(U,2h-2),&z=1,\\
\min(2U,2z(h-1)),&z\ge2,
\end{cases}
\qquad
J_z=
\begin{cases}
\min(U,z(2h-z-1)),&z\le h,\\
U,&z>h,
\end{cases}
\]

and requires

\[
\max(0,R_{i0}+R_{i1}-M_{z_i},
R_{i0}-J_{z_i},R_{i1}-J_{z_i})=0
\]

for every pair. Thus signed planning targets, which may equal \(-1\),
are never substituted for actual nonnegative residuals in the acceptance
test.

One apparent endpoint discrepancy in the implementation is harmless:
it takes \(J_z=U\) already at \(z=h\). Because \(z\le k\) and
\(U=h^2-k-eF\le h(h-1)\) when \(z=h\), this equals the displayed
formula exactly.

The validator also checks the signed total-budget identity

\[
s(A_0+A_1)=2k(m-1)-2S,\qquad
S=R_s(m)(m+d)-s m^2.
\]

This confirms that unequal angle widths use the baselines \(2e w_j\),
with \(eF\) common filler contribution. A symmetric \(eW\) baseline
would be wrong for unequal angle widths; it is not what the code uses.

## 6. Every successful disjoint-component certificate

The 498 accepted source cases satisfy, with \(h=d\),

\[
\left\lceil\frac{s}{2}\right\rceil\le k<s,\quad
n=s-k>0\text{ even},\quad
m=\left\lceil\frac{s d^2}{k}\right\rceil-d,
\]

\[
W=m-d,\quad A=d^2-k\text{ odd},\quad
S=k(m+d)-s d^2,\quad 0\le S<n,\quad A\ge2H,\quad H=d-1.
\]

The exact identity

\[
sA=k(W+H)-S
\]

is independently checked. The pairs partition into \(n\) double
components and \(k-n\) singleton components: their total size is
\(2n+(k-n)=s\), and there are exactly \(k\) components, one for each
core label. Thus no missing label or extra core point is hidden in the
component count.

The alternating parity adjustment gives component angle totals
\(H+\omega\) and \(H-\omega\), with net changes \(+\epsilon\) and
\(-\epsilon\), where \(\omega=W\bmod2\) and \(\epsilon\in\{0,1\}\).
All scalar residuals are odd. Summing
\(D_{ij}=(A-R_{ij})/2\) therefore gives

\[
\sum_iD_{i0}
=k\lfloor W/2\rfloor-(S+\epsilon)/2,\qquad
\sum_iD_{i1}
=k\lceil W/2\rceil-(S-\epsilon)/2.
\]

Integrality forces \(\epsilon\equiv S\pmod2\), exactly as asserted
by the producer. The missing totals are nonnegative. Each actual
one-unit demand increase reduces a residual by two; the checked
positivity and component bounds after these changes replace every
large-\(s\) crude estimate. No assumption \(s\ge100\) is used in these
accepted small certificates.

For every accepted case the audit calls the full packing routine and
then independently examines every resulting slot. It verifies:

- each block has width two or three, with the correct total head width;
- each positive pair count is at most \(\lfloor d/2\rfloor\);
- each block uses at most \(k\) marks;
- no double has two positive members in the same block;
- actual scalar evaluations are exactly \(2B\) times each slot count;
- resulting scalar residuals match the claimed positive residuals;
- each component's total residual is at most \(2H\).

For completeness, the strict double packing bound has a simple exact
proof. If a component has \(T<2q\) tokens on \(q\) cyclic slots, its
nonzero occupancies are one or two, and if any two occurs, at least one
one occurs. Every integer subtotal \(u\in[0,T]\) is then a subset sum:
use \(\min(\#\text{twos},\lfloor u/2\rfloor)\) twos and fill the
remaining amount with ones. If all twos have been used, the remaining
amount is at most the number of ones because \(u\le T\); otherwise it
is zero or one. Assigning whole slots to a member realizes its quota
without violating the disjoint-support requirement.

The audit additionally reconstructs the lower-envelope intercepts and
checks all integer core labels: the minimizing first-factor pairs are
exactly the prescribed singleton or double component. Thus the parity
schedule and the owner ties are both checked, not just their total
dimensions.

## 7. Dependency impact and limitations

Every accepted finite case reaches corank zero directly. The proof does
not use the generic corank-divisibility theorem, a numerical congruence
rounding rule, or extrapolation from sampled tensor ranks.

The full implication to all even square formats uses:

1. the actual-factor pure, asymmetric GUC and disjoint-component transfer
   theorems, independently reviewed by the geometric auditor;
2. the separately proved large-axis theorem and short-head tail;
3. the finite arithmetic certificates audited here;
4. the 13 original-Jacobian certificates, plus the small-axis seeds,
   independently replayed by the root;
5. the universal width-two border and the parity induction above.

The active Lean arithmetic candidates establish a signed identity and an
abstract two-step finite induction under supplied hypotheses. Their
verification, even when successful, does not by itself formalize the
geometric hypotheses, certificate checker, or assigned square parent.

Execution totals, exact remainder, stream digest and full disjoint
packing counts are in certificate_audit.json. The original replay is
scan_replay.log; the independent validator is check_certificates.py and
its full per-axis output is certificate_audit.log.
