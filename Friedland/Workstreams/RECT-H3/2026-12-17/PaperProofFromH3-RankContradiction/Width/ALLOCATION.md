# Allocation inputs and endpoint comparison replay

All dimensions and strict inequalities are those of WIDTH_GEOMETRY.md.
The arbitrary two-piece packet construction used here is
NEGATIVE_BEYOND §2; its continuation of the finite subset sums is valid
at \(s\ge8\). The lists themselves are inherited allocations, checked
against the requirements of the actual-column proof below. This packet
does not rely on the headline \(s\ge60\) theorems as if they applied
directly.

## A. Short private-donor branch

For \(Y<W,\ L\le2(W+Y)\) the Euclidean variables of NEGATIVE_BEYOND
are \(J=L-Y,\ R=Y,\ q=1,\ G=L-2Y\le2W\).
Set \(u=(cJ-\sigma)/L\), \(m=\lceil uR/J\rceil\), \(p=u+m\).
There are \(u\) low \(s\)-label groups and \(c-u\) high
\(s+1\)-label groups. Give each of the first \(m\) low groups one
private donor; the others none. Since \(p=\lceil uL/J\rceil\le c\)
the donors are distinct. Here the ordinary demands
\(P=W+Y\) or \(P=2W-G\) are nonnegative, sum \(\le pW\), and
do not exceed \(\kappa\). NEGATIVE_BEYOND §§1–3 round the unmatched
odd demand if needed, reserve shared units and assign the balanced
remainder in the length-\(W-2\) templates. The \(s\ge8\) refinements
in FORTYEIGHT §1.1 give at most 12 ordinary templates per receiver
and six for a private receiver: for \(R\ge16\) at most seven
complementary pieces are used; at least three complement pieces
leave length \(<2(W-2)\), requiring at most three final pieces.
For \(R<16\) the initial length is at most \(W+16=(W-2)+18\);
each free unit or complement uses at least two, so at most nine are
used while length remains at least \(W-2\), or ten before a single
finishing piece. For a private receiver with a tiny-bin stage,
\(G>W\) forces its original length at most \(W-1\); hence after
rounding and any complement it needs at most two final tiles.
These are the template counts consumed by the geometric proof.

Since \(u>(J-1)c/L-1>J-2>48\), the number of unused candidate
bridge templates is at least \(p-B>24\) before subtracting the
12+12 endpoint ordinary incidences (\(B\) is the total bridge
count). Thus the greedy bridge matching preserves cleanliness.
For template-source matching the two maximum forbidden degrees
sum to at most \(10+2\cdot12+1<c\); a bipartite graph of order \(c\)
on each side with that condition satisfies Hall
(small left sets have enough neighbors from one member, large
ones have every right vertex as a neighbor). This uses the actual
low/high source groups, never a repeated virtual donor.

## B. One exception per active cluster, \(Y<W,\ L>2\kappa\)

Let \(v=\lceil cY/L\rceil\le r-sc\). The cluster size bound for
the geometric proof is \(K=L/15+1\). When \(Y\ge15\) use MULTICAST
§§1–2 with one exception per cluster. At a lower-size cluster with
\(h=\lfloor L/Y\rfloor\), the needed even increments with one
possible odd fit because
\((h-1)(Y-1)>2W(Y-1)/Y>W\). Also \(v>Y\ge15\) ensures the
small-\(B\) ordering of non-endpoint clusters is possible.

For \(1\le Y\le14\), use SMALL_Y as modified by FORTYEIGHT §1.2:
budgets \(L,\dots,L,b_v\) sum to \(cY\), fill each by residuals
\(\kappa\) and at most one remainder. An inactive singleton gets
no exception and ordinary list length \(\kappa\).
Since \(L>2\kappa\), full remainders are \(<L/3\), and the last
remainder is at most \(b_v/3+2\kappa/3\); their sum \(P\) is
strictly below \(c(Y+1)/3\). Active owners number at most
\((cY-P)/\kappa+v\). Normalize odd lists by subtracting the
shared unit per endpoint as in the pinned construction.
A small remaining list starts a shortfall chain; its complement
goes into a fresh inactive list of length \(W+Y-(Y\bmod2)\).
The shortfall drops by at least \(\rho\) per link
(\(\rho=Y,2,Y-1\) in the even, \(Y=1\), odd \(Y\ge3\) cases).
Thus at most \(P/\rho+v\) templates and fresh inactive owners
are needed. At \(\ell=\max(5a-2,2\kappa+1)\) and
\(v_0=(Y+1)/\ell\), the fixed endpoint check guarantees the
active+chain bound is \(<c\), leaves \(B\) untouched inactive
lists in the even case, and supplies the required short templates
for \(Y=1\). In the odd cases it also guarantees \(B>4\).
All remaining positive lists are at least \(W-2\), of length
at most \(W+14\le2(W-2)\), so a final tile can touch only two
lists and each cluster meets at most three such tiles and one
incoming chain piece. The shared endpoints are matched by Hall
as in SMALL_Y §2 (for even \(Y\) place unused inactive lists first;
for odd \(Y\) each endpoint forbids at most four templates).
The actual source matching forbids members of the two recipient
clusters as in MULTICAST. The same \(K\) bounds clusters here.

For the fixed and exterior tests, the first construction scalar margins
use \(\ell=\max(5a-2,2W+3)\), \(b_0=1-(a-2)/\ell\),
\(C_*=\max(1,ab_0/(s+1)-1)\), and \(\widehat K=1/15+1/\ell\).
The signs \(L\ge\ell,\ b/L\ge b_0,\ c/L>C_*,\ K/L\le\widehat K\)
follow from \(L>2\kappa,\ b\ge4a,\ c>L\) and the integral
\(E+\theta<(s+1)L\) with \(E+\theta=abL/(L+c)\).
The checked margins give \(6s+6\le b,\ 8K+11<c\),
\(N-2aK>2L\), and \(f(2s)-E>L+K+2\), using
\(r-N\le(2K+5)s+4\) and
\(f(2s)-E>sL-4s^2+2s-W\).
The initially prescribed lists use at most \(5s\) ordinary labels,
so \(s+1+5s+5\le b\) is enough for the second projections;
after one exception the first dimension \(a-s-1\ge s\).
Since \(L>b\) the exterior bound implies \(N>L+2aK+b\),
and in particular \(N\ge4a-6\) from \(K>2\).

## C. Up to three exceptions per cluster, \(Y\ge W\)

Use \(M=3\) and \(K=3L/Y+1\). Split the \(v\) actual exceptions
into threes and at most one nonzero remainder. If the sum of the
floor cluster sizes is too small, put the remainder cluster at
its upper size first (FREE_M). For size-three lower clusters,
\(3L/Y\ge Y/W+2\) implies \(h-1>Y/W\) with
\(h=\lfloor3L/Y\rfloor\); hence the residue \(A<Y\) satisfies
\(A\le(h-1)W\). Thus the allocations in MULTICAST §1 give each
positive ordinary demand in \([W,\kappa]\), at most one odd per
cluster, and \(\sum_{\rm cluster}d_i\le mL\).
Each cluster has a positive ordinary list. There are \(>Y/3>10\)
clusters, so the multicast placement and bridge matching apply.
At most two short templates meet each cluster. Each positive
ordinary list, of adjusted size \(\le P_i+1\), meets at most
\(2+(P_i+5)/W\) templates (discard both boundary tiles and allow
total discount four for short interior tiles). Consequently
\(v_i\le3s+(Y+5)/(s-1)\) ordinary source labels. The forbidden
degree sum in MULTICAST §2 is at most \(8K+2Y/W+9\).

Use \(\ell=\max(5a-2,W+s(s+1)+1)\), \(b_0,C_*\) as above,
\(\widehat K=3/W+1/\ell\). The fixed endpoint checks give
\(b-s-m-v_i-5\ge L B_0>0\) (substitute
\(Y<L-s(s+1)\) in the bound for \(v_i\)),
\(c>8K+2Y/W+9\),
\(N>mL+2aK+b\) and \(f(2s)-E>mL+K+2\).
Here \(r-N\le(2K+Y/W+4)s+m+3\);
\(r>ab-(s+1)L\), \(m\le3\), \(b<L\) and
\(f(2s)-E>(s-1)L-3W\) give the stated transfer from the
normalized scalar checks. As \(K>2\), the \(N\) bound again
implies \(N\ge4a-6\). The first projection and two-owner
independence need only \(a\ge2s+3\), which is an immediate
consequence of \(a\ge3s+1\). No large-three-owner rank hypothesis
from WIDE_FREE is used here.

## Replay and limits

Original input commits are in PAPER_INPUTS.sha256.
At fixed fc29f194, projective_cover.py (assertions enabled)
reproduces its archived output byte-for-byte:
100 construction endpoint groups; 1,172 outer leaves of which
92 are width exits. SHA256 of the output is
dfe918becab1a26fefc6ef86919cef59297f6abd445eabd905f78763790a5a98
(0.473 s, peak RSS 10,624 KiB). To replay, from the checkout:

    pin=fc29f194675232a073a87817aef5ecbf99bffc40
    dir=Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25
    git show "$pin:$dir/projective_cover.py" > projective_cover.check.py
    python3 projective_cover.check.py > projective_cover.check.log
    git show "$pin:$dir/projective_cover.log" | cmp - projective_cover.check.log

This code supplies the finite scalar comparisons, not a rank test.
WIDTH_GEOMETRY.md verifies why the corresponding allocations,
on actual normalized equations with the exterior incidence, imply
the full literal tangent result. This audit **does not** apply
to FORTYEIGHT's \(s\ge20\) large-residual geometry, which the
PROJECTIVE_COVER branch does not consume. No Lean validation.
