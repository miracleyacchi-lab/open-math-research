# Short-third 14≤a≤62: exact q=1 literal packet certificates

**M+C (finite allocation certificate, with a general q=1 rank
lemma; no dense tangent-rank sampling).** The independent arithmetic plateau scan covers 15,187 first critical widths for 14≤a≤30 and 249,085 for 31≤a≤62, using archived theorems and exact-J seeds. Of 304 and 71 remaining starts, 291 and 69 respectively have verified literal packet certificates via the rank argument below. The leftover bases are solved separately in SMALL_Y_BASES.md and TWO_EXCESS_BASES.md. Once any first width is verified, G59 propagates its constant-J plateau.

## 1. Complete arithmetic search of critical plateau starts

Write \(d=L-c>0\), \(s_{\rm gap}=c-b=a-2-d\),
\(D=a+s_{\rm gap}-2\), \(P=aDd\). Fix a, d and b parity.
A critical J satisfies \(J-4<P/(2b+D)\le J\), and the
minimum positive J in the residue class modulo four gives
the last plateau. Scanning each parity to two beyond the
first possible last plateau width includes every first
critical width, including possible jumps over empty plateaux.
After a full first width, G59 applies throughout the
constant J plateau. At an individual width, use the known
\(b\le3a\), canonical positive/equality, CYCLIC_TRANSFER,
PARITY_FREE_PEELING, NEGATIVE_BEYOND, or SMALL_Y numerical
tests as shown in the executable. All construction proofs
are dependencies from the current shared archive; they
are not inferred from these arithmetic checks.

Also track exact independent earlier seeds by convexity
deletion. At a known full critical b and slack \(\sigma\),
every same-residue \(J'\le J-4\sigma\) gives independent
\(r_0(J',b)\) literal old tangent spaces (drop at least
\(\sigma\) labels). If \(J'\le a d/2\) and the adaptive
fixed-active capacity at this b also pays \(J'\), the
literal descent of that independent seed applies.
Here the minimum positive residue \(j_{\min}\) in the
parity gives the smallest old budget
\(r_{\min}=[a(x-a+2)+j_{\min}]/4,\ x=b+c\).
The excluded ordinary matrix ranks are up to the maximum
\(m\) with \(m(x-m)\le r_{\min}\) a direct radial-pair
incidence (its projective dimension is one smaller).
The old rational-curve low-A-flattening bound excludes
all ranks through the maximum \(k\) with
\(k(x+a-k-1)\le2(r_{\min}-a+1)\); dividing by the ordinary
curve normal rank makes the displayed bound largest at
that rank equal to one, and there is again a strict
projective dimension margin. Thus \(K=k+1\).
For these a the certified \(m<a/4,k<a/2\) because
at those fractional thresholds the lower bound exceeds
the minimal budget. Their exclusion margins are increasing
in x, so valid at every later b in the same J' lift.
The fixed-active chart uses \(p\le\lfloor m/2\rfloor\),
\(g=K-p\), \(2g\le a-2\), and capacity \((p+1)g\);
the tested nearest integers maximize this capacity among
the allowed p's. The procedure is chronological: a full
b used as seed is already proved when recording its seed.
For an unsolved first width, ranks at a later width on
that same plateau are never used backward.

## 2. Actual q=1 local proof with certificate conditions

Use the NEGATIVE_BEYOND chart at pinned commit 66453725,
blob 16109b86bb5c14508f4590471d35f9013210754a,
Friedland/Workstreams/RECT-H3/2026-12-15/contact-planes-and-global-negative-peeling/NEGATIVE_BEYOND.md,
and the PEELED_TRANSFER genuine moves and packet lemma it cites.
Instead of the old coarse \(s\ge30\) numerical estimates,
assume the following certificate conditions, all directly
verified below: strict negative \(E=sL+Y\), \(s\ge6\),
\(L=J+Y\) with \(0<Y<J\), \(W=s(s-1)\), \(G=J-Y\le2W\),
and actual clean packet arrangement. There are \(u=(s+1)c-r\)
low groups of s labels and the rest high of \(t=s+1\).
Exactly \(m=\lceil uY/J\rceil\) low receivers have one
private high donor each, others none. Each high donor
is used privately at most once. Label one exceptional
high owner with first-order move weight 1, the other s
weights 0. Its remaining s-label ordinary packet can be
used at second order; unassigned highs have any s-label
packet. Every low has an ordinary s-label packet. Each
donor is used at most once in the ordinary stage.
A packet has one free shared unit and two even pieces,
whose total length is ≤W−2, with the exact divided
first/second-order lift from the pinned packet lemma.
The free unit is either an extra ordinary two-test unit,
or one bridge test at each of two targets, or unused.
The proof permits unused pieces by discarding excess
tests after a genuine full two-way split.

Let \(P_i=2W-G\) for a receiver with one private high and
\(P_i=W+Y\) otherwise. For a paired receiver require \(P_i-1\)
ordinary tests plus one shared clean bridge; otherwise
\(P_i\) ordinary tests, allowing one discarded extra row.
Match bridge targets in disjoint pairs. Ordinary sources
never equal target or partner low groups. Bridge donor
is distinct from both their low groups and private donors,
and does not supply ordinary pieces to either endpoint.
These are exactly the clean exclusions guaranteeing the
literal separated bridge in §5 of NEGATIVE_BEYOND.

For each target let fixed labels be its s owners, all
labels of any private high group and each distinct ordinary
source group, and if bridged the donor labels i,k and the
partner pivot \(\beta\). Count a private group only once
if also an ordinary source. The additional certificate
gate is **fixed labels ≤b** and **exterior \(N>L\)**
where \(N=r-\text{fixed}\). It is sufficient here:

Projecting first and second by the low owner's s directions,
all named second factors can be made independent
since the old second dimension is b; first directions need
independence only within one group of size at most t,
and \(a-s\ge t\) by the same adjacent gate (also checked
directly for these certified widths). For a private high
group the F constraints on its exceptional-vs-repeated
cells are disjoint from the repeated ordinary edges, even
if the same group sends ordinary tests to this target.
A bridge gives exactly the already proved specialization
of NEGATIVE_BEYOND: on the P side replace the radial at i
by \(F(u',y_\beta)\), retain radial at \(\beta\) and k,
and take desired \(F(x_k,y_\beta)\); this is four separate
cells in a 3-by-2 rectangle. The Q side is the transpose.
The bridge donor and the partner pivot were forbidden
from the other's ordinary/own-private lists where needed,
so these second columns do not collide with the ordinary
or private blocks. Stacks of distinct named second vectors
separate the block systems even if the first stacks across
different groups overlap. Ordinary raw radials are
independent in their own cells. Consequently for the
target \(F\) the exact upper bound before exterior tests is
\(N+\kappa_s-(2sl+P_i)=N+l\Delta\), where l=0 or1,
\(\Delta=f(t)-E>0\).

For l=1, given F, the private lift \(G\) has dimension
at most \(N-\Delta\); differences of two solutions kill
the full private group's rows and columns, after which
the unchanged named radials have independent second
directions. At a normalized bridge keep the G radial
at i undivided, so it evaluates at \((x_\alpha,y_\beta)\);
the radials at \(\alpha,\beta,i\) are distinct cells of
a two-by-two chart, with two independent first factors.
All test-rank claims can be seen by coordinate
specialization or generic rank-open as in the pinned proof.
The same fixed≤b bound pays for the second vectors in
the private quotient as well, and \(a-t\ge2\).
No donor relation is used in both orders: the l=1 first
private rows are generated from a complement to the
repeated packet kernel, exactly as in PEELED_TRANSFER.

It remains only exterior elimination, which is simpler
than the large-s statement because l≤1. If l=0, N
independent generic radial conditions kill an N-dimensional
F space. For l=1, F=0 leaves a homogeneous lift G of
dimension at most N−\(\Delta\), also killed. No nonzero
rank-one F can satisfy all exterior radial pairs when
N>L: both exterior factor lists are generic full-spark,
and each linear factor can vanish on at most a−1 or b−1
indices. For rank≥2 nonzero F and nonproportional G,
the two bilinear equations cut codimension two on the
product of the exterior factor spaces (the rank≥2 form
is irreducible and G is not a multiple). Their joint
projective dimension is at most \(2N-1\), so N independent
exterior pairs exclude the stratum. Finally \(G=\lambda F\)
forces F to kill both axes of at least one additional
private owner (weights 0 and 1). Together with the s old
owners these are t independent own axes. Even discarding
one normalized bridge radial, the F space at fixed
labels has dimension at most \(N+1-\Delta\); N exterior
pairs kill it by projective incidence. The finite choice
of the extra owner adds no dimension. This also covers
\(\lambda=0\). Thus no multi-lift constant/varying-ratio
rank lemma or numerical s≥30 requirement is used.

The normalized bridge and ordinary/high arrows share
the common genuine parameter space of the pinned proof:
each target or matched pair's nonempty rank open need
not use the same special witness, but the opens meet in
that irreducible space. Quadratic division and first-order
private division are actual arm operations at finite
nonzero parameters. Therefore the full-rank conclusion
and integer-grid interpolation are valid for every checked
certificate, not hypothetical generic test rows.

## 3. Exact replay results

The scan visits 249085 plateau starts. It classifies
106702 by known b≤3a, 117436 by canonical positive,
11783 by parity-free peeling, 11582 by exact adaptive
seed, 1128 by cyclic, 383 by negative beyond, and 71 open.
The independent packet verifier accepts 69; max fixed
count 133, min (b−fixed) 107, min (N−L) 2499, min s=14.
The two excluded cases in this 31≤a≤62 interval are (38,640,675) and (50,1141,1188). The same verifier handles 291 out of 304 remaining starts for 14≤a≤30 and compares all 15 leftover formats against the two supplemental manuscripts.
Run the following with Node; detailed packets are
generated reproducibly but only summary is logged here.


See `verify_short_packets.mjs` and `short-packets-all.log`. All leftover bases are covered in SMALL_Y_BASES.md and TWO_EXCESS_BASES.md.
