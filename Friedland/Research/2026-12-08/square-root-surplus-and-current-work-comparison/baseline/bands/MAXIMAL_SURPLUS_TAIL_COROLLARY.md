# Maximal-surplus parity tail and a both-parity quadratic tail

2026-12-08 JST. This is a separate corollary of the now-frozen new detector
theorems. It leaves the old-input proof
`UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md` unchanged. All span
claims refer to the original tangent map over \(\mathbb C\) at exactly
the critical number of actual rank-one tensor points.

## 1. Frozen dependencies and definitions

The following current-round sources were read and pinned by SHA-256:

| Source | SHA-256 |
|---|---|
| `../geometry/FULL_GAMMA_STAR_CORE.md` | `aaeea0cad1c4871ec6e02a237e071fd2f7d9b9036affba6f099c6036a4ede286` |
| `../geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md` | `89bcac76494fa6e19fc1d32a93c6c58ca35eee5f7447ea9a4ac000bba03b4ce6` |
| `../root/OPENNESS_TRANSFER.md` | `3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24` |
| `UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md` | `7c6a7d91231a9c634e399558c1f2f482e0359a0d3510ce9bbcdff34b8e204310` |

The old \(\nu=3\) detector is
`sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`, Section 5, Git blob
`52fb2523512efc953fce06af485ef3be0426ccae`. The exact width-one border is
`sources/EXACT_BORDERS.md`, Git blob
`90486327b5579ad4a636ad67c55373fa6623e8bb`.

Let

\[
a=2s+1\ge49\text{ be odd},\qquad j=s\bmod4\in\{0,1,2,3\},
\qquad C=a(a-2)^2,
\]

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\tag{1}
\]

For \(m=s+2q\), put \(k=R_a(m)-aq\) and
\(\gamma=4k-a\). The exact critical identities are

\[
\gamma(a+2m-2)-C=4\sigma,
\quad\sigma=R_a(m)(a+2m-2)-am^2,
\quad0\le\sigma<a+2m-2.
\tag{2}
\]

Hence \(\gamma\) is the smallest positive integer in the residue
\(-a\pmod4\) at least \(C/(a+2m-2)\). It decreases, possibly by
carries, as \(m\) increases through this parity.

## 2. Every lower remainder is included

Set

\[
\boxed{G_{\max}=s-1+j.}
\tag{3}
\]

The full maximal-star theorem proves the universal actual detector at
\(\gamma=G_{\max}\). The next positive allowed surplus is
\(G_{\max}-4=s+j-5\). For \(j=0,1,2\) this is at most \(s-3\),
so every lower surplus is in the old ordinary range. For \(j=3\) it is
\(s-2\), covered by the separate one-overflow theorem; the following
surplus is \(s-6\) and all further ones are ordinary. Therefore for
every positive

\[
\gamma\le G_{\max},\qquad \gamma\equiv-a\pmod4,
\tag{4}
\]

the full \(\gamma\)-row universal detector persists on a nonempty
open of unrestricted mixed tuples.

For every such \(\gamma\), \(k=(a+\gamma)/4\le s\), since
\(k\le(3s+j)/4\le s\). Thus
\(k\le a\) and \(k-1\le(s-1)^2\). The expected-core open exists,
and its dimension is

\[
Z(\gamma)=as^2-\frac{a+\gamma}{4}(a+2s-2).
\tag{5}
\]

There is no vacuous small-kernel exception to the plane-extension argument:

\[
Z(\gamma)\ge s(2s-1)(s-1)>(s+2)s^2\ge\gamma s^2
\tag{6}
\]

for \(s\ge24\). The strict middle inequality is equivalent to
\(s^2-5s+1>0\). In particular \(Z(\gamma)>\gamma\).
The transferred full detector open meets this expected-core open.
The original cross-head reconstruction then yields span whenever
\(\gamma q\ge Z(\gamma)\).

## 3. Exact maximal-surplus tail for one parity

Define

\[
\boxed{M_{\max}=s+2\left\lceil
\frac{Z(G_{\max})}{G_{\max}}\right\rceil.}
\tag{7}
\]

**Theorem 1.** For every integer \(m\ge M_{\max}\) with
\(m\equiv s\pmod2\), the original tangent map spans at exactly
\(R_a(m)\) points.

Indeed \(4Z(\gamma)=C-\gamma(2a-3)\), and at (7) the slack is
\(G_{\max}\lceil Z(G_{\max})/G_{\max}\rceil-Z(G_{\max})\), between
zero and \(G_{\max}-1\). The count is exactly critical because its
denominator exceeds \(G_{\max}\). At every later width, the critical
surplus is positive and at most \(G_{\max}\). Section 2 supplies the
actual theorem for that width's own remainder, and

\[
\gamma q-Z(\gamma)=\sigma\ge0
\tag{8}
\]

proves full span. This checks all carries rather than retaining the same
\(k\) past its valid interval.

Equivalently, (7) is the least integer of parity \(s\) at least

\[
T(G_{\max})=\frac{C}{2G_{\max}}-\frac{a-2}{2}.
\tag{9}
\]

The four exact real thresholds before parity rounding are:

| \(j\) | \(T(G_{\max})\) |
|---:|---|
|0|\(a^2-3a/2+2+3/(a-3)\)|
|1|\(a^2-7a/2+2+1/(a-1)\)|
|2|\(a^2-11a/2+10-9/(a+1)\)|
|3|\(a^2-15a/2+26-75/(a+3)\)|

The rounding adds less than two. In particular the maximal-surplus parity
tail begins below \(a^2\) throughout the stated \(a\ge49\) range.
This is a result for one width parity, not yet a both-parity conclusion.

## 4. A both-parity tail using the inherited exact width-one border

Let \(G_3\) be the largest positive integer at most \(s-3\) with
\(G_3\equiv a\pmod4\), and put

\[
\boxed{G_*=G_3+2.}
\tag{10}
\]

Explicitly:

| \(j\) | \(G_3\) | \(G_*\) | Source for the top \(\nu=1\) level |
|---:|---:|---:|---|
|0|\(s-3\)|\(s-1\)|new maximal-star theorem|
|1|\(s-6\)|\(s-4\)|old ordinary detector|
|2|\(s-5\)|\(s-3\)|old ordinary detector|
|3|\(s-4\)|\(s-2\)|new one-overflow theorem|

All lower positive \(\nu=1\) levels are included by Section 2.
Define

\[
\boxed{M_*=s+2\left\lceil\frac{Z(G_*)}{G_*}\right\rceil.}
\tag{11}
\]

**Theorem 2.** For every integer \(m\ge M_*\), of either parity,
the original tangent map spans at exactly \(R_a(m)\) actual points.

The \(\nu=1\) parity follows from Section 3 with cap \(G_*\).
For the other parity, take a target \(m\ge M_*\), and let
\(u=m-1\), \(D_u=a+2u-2\). Its predecessor has the \(\nu=1\)
parity and is at least \(M_*\).

Since \(G_*\le s-1<a/2\), inequality (11) in the old-input note gives
\(q>s^2\) at the start and at all later source widths. Therefore
\(D_u>a^2-2\), and

\[
\frac{a(u+1)^2}{D_u+2}-\frac{au^2}{D_u}
=\frac a2-\frac{C}{2D_u(D_u+2)}\in(s,s+1).
\tag{12}
\]

Thus the critical increment is \(s\) or \(s+1\), and the target
surplus differs from its predecessor's by \(-2\) or \(+2\),
respectively.

If the target surplus is at most \(G_3\), the old \(\nu=3\) full
detector, unrestricted deformation, and expected-core calculation prove
it directly. Otherwise the target surplus is at least \(G_3+4=G_*+2\).
Its predecessor's surplus is at most \(G_*\), so (12) forces equality:
the source surplus is \(G_*\), the target surplus is \(G_*+2\),
and the critical increment is \(s+1\).

The inherited exact border criterion for \(l=s+1\) requires
\(2R_a(u)\ge s(2u-s)\). Writing \(u=s+2q\),
\(R_a(u)=aq+k\), its exact excess is

\[
2R_a(u)-s(2u-s)=2q+2k-s^2>0.
\tag{13}
\]

The border is therefore valid at precisely the required critical count.
It glues to the already proved source span on the common actual-factor
rank opens. This proves Theorem 2, including the width-one carry cases.
No inference from \(R_a(m)+1\) points is involved.

## 5. Explicit uniform bound and arithmetic controls

Equation (11) is the least integer of parity \(s\) at least
\(T(G_*)\), with rounding less than two. From
\(G_*\ge(a-9)/2\),

\[
\begin{aligned}
M_*&<\frac{a(a-2)^2}{a-9}-\frac{a-2}{2}+2\\
&=a^2+\frac92a+52+\frac{441}{a-9}\\
&<a^2+\frac92a+64\qquad(a\ge49).
\end{aligned}
\tag{14}
\]

Consequently the following simple both-parity bound holds:

\[
\boxed{a\ge49\text{ odd},\quad
m\ge\left\lceil a^2+\frac92a+64\right\rceil
\ \Longrightarrow\ \operatorname{Spans}(a,m,m,R_a(m)).}
\tag{15}
\]

The exact threshold (11) is usually smaller than (15).

`check_maximal_surplus_corollary.py` separately replays the maximal caps,
their complete lower-remainder classification, critical endpoints and
carries, the four real threshold expansions, the joint parity/border
cases, and (14), using exact integer or rational arithmetic. Its results
are in `MAXIMAL_SURPLUS_CHECKS.json`. These are arithmetic controls for
the displayed proof; the current geometric determinant and incidence
proofs remain the sources for the infinite detector statements.

The theorem does not cover every width \(m\ge a\), does not claim a
new literature priority result, and has not been translated into a
geometric Lean kernel proof. Earlier closed small dimensions remain
separate inherited results.
