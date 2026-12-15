# RECT-H3: exact uneven pairs, hybrid receiver rank, and reserved-weight packets

2026-12-15 JST. Continuation of h3_full_receiver/PROOF.md (exact weighted receiver quotient), h3_primal_cross/PROOF.md (crossing rank and uniform cycles), and earlier critical-line/ghost research. The new results below are symbolic, with no upper bound on the tensor parameters. They do NOT settle unrestricted H3.

## 1. Exact target and notation

The original Left to Solve H3 is

https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3

For every 4 <= a <= b < c < (a-1)(b-1), put
    L=a+b-2, n=ceil(abc/(L+c)), E=ab-n.
Find n actual rank-one factors whose tangent spaces span the whole a*b*c-dimensional tensor space, with the factor coordinates in {0,...,2abc}. Full complex Jacobian rank implies the integer-coordinate statement: choose a nonzero abc-row square minor (total degree at most 2abc), and use the elementary nonzero polynomial grid lemma, iterating the univariate root bound. Thus any full-rank theorem below proves precisely the H3 conclusion on its stated domain, not just a dimension count. The public H3 page and its H3.R1.H2 child were reopened today; R1.H1 is marked proved, R1.H2 open, with exclusions (4,b,b+1), (5,b,b+1), (4,2j,2j+2), (6,2j,2j+4). We work on the stronger original H3 domain without those exclusions.

More generally let R freely generic actual radial pairs (x_i,y_i), L<=R, E=ab-R>=L. Define W=ann(span_i x_i tensor y_i), and K_i={F in W: F(x_i,-)=F(-,y_i)=0}. For an owner group S of size s, set D_S=intersection_(i in S) K_i. Then
    dim W=E, dim W/K_i=L,
    d(s):=dim D_S=[E-sL+s(s-1)]_+,
for s<=min(a,b). This follows from quotienting the s independent x/y directions, then imposing the remaining freely generic R-s scalar products. Here [v]_+=max(v,0). Nonparticipating original owners are retained as radial conditions when we consider smaller third-axis blocks; no radial conditions are lost. For c participating axes and m owners the conormal is ker(F maps C to W -> (F(z_i) mod K_i)_i). The true conormal dimension is denoted rho; by dimension count rho >= [cE-mL]_+.

An owner grouping t_j places all its z's initially on e_j. The initial conormal is direct sum D_j, and the receiver cokernel is Q_j=(direct sum_(i in j) W/K_i)/(common image of W), dimension t_j L-E+d(t_j). The elementary first-order rank increment is the rank from initial kernel to true cokernel (or any lower bound on it); block triangular minors are enough. This rank fact is proved in the predecessor h3_primal_cross.

## 2. Exact TWO-axis theorem without equal occupancies

**Theorem A.** For any 1<=t, t+1<=min(a,b), R>=max(L,t+1), E>=L, the actual mixed conormal on TWO third axes, with t+1 participating owners and all R radial labels retained, has exact dimension
    rho_2=[2E-(t+1)L]_+.                              (1)

Proof. Use groups of sizes 1 and t, and perturb only the t receiver owners towards the singleton source axis with pairwise distinct weights. The previous full-receiver theorem with s=1 gives transfer rank min(d(1),tL-E+d(t)). The singleton receiver has zero cokernel, so the t-group conormal is not itself corrected. Thus
    rho_2 <= d(t)+[d(1)-(tL-E+d(t))]_+
           = max(d(t),2E-(t+1)L).
But L>=2t, because a,b>=t+1. Hence
    d(t)=[E-tL+t(t-1)]_+ <= [E-(t+1)L/2]_+
                            <= [2E-(t+1)L]_+.
This proves the upper bound; the general dimension count gives equality. One can use z=(1,0) on the singleton and z=(eps lambda_i,1) on other owners, with finite nonzero eps on an open set. All factors are genuine. QED.

Notice (1) computes expected corank even below exact balance, not merely the zero case. It avoids the older balanced one-to-one grouping restriction.

## 3. Arbitrary original H3 parameter: improved bound by unequal grouping

Set k=floor(n/c), r=n-kc, q=c-r, h=E-kL. In the strict range, k>=1, 2k+1<=a, n>=L, and cE<=nL. These arithmetic facts were proved in the predecessor; for clarity n>c since c<ab-L, and n<ac/2 because
 ac/2 - abc/(L+c) = ac(a+c-b-2)/(2(L+c)) > a(a-1)/6 >= 2.
Also (b+1)(ab-L)>=L^2 by concavity in a between a=4 and a=b, so c(ab-L)>=L^2 and n>=L. In the residual h>0, both q,r>=1 and h<=rL/c<L.

Take x=min(q,r) two-axis packets of (2k+1) owners each, deliberately split as (1,2k), NOT (k,k+1). Theorem A gives [2h-L]_+ per packet. All other owners go on q-x axes of k owners each (if q>r) or r-x axes of k+1 each (if r>q). The sum of owners is n. If at least two leftover axes, the earlier exact uniform-cycle theorem applies to that block: 2k<=a, and if r>q then n/c>k+1/2 implies 2(k+1)<=a. Residual is h per small axis or zero per big axis. If precisely one leftover axis, its conormal is d(k) or d(k+1), respectively. Blocks have disjoint third-factor support but the SAME actual W and radial conditions. Their actual mixed maps split directly and their individual generic rank opens intersect. Thus, for every strict H3 parameter with h>0,
    p=k(k-1), B=[k(k+1)-L+h]_+,
    eta = p if q-r=1, B if r-q=1, and 0 otherwise;
    rho <= (q-x)h+x[2h-L]_+ + eta.                   (2)
If h<=0 uniform prefix already gives zero. For even c the singleton term eta vanishes. Formula (2) is unconditional for all original parameters, although the minimum with old bounds can be better, notably when eta>0.

**Corollary 1 (all half-integer occupancies).** For EVERY strict H3 triple with n/c=k+1/2, no parity constraint on a or b, no restriction on k, perfect or rounded, H3 holds. In fact r=q and h<=L/2; (2) vanishes. This fully settles this occupancy level, including k=1 and all arbitrarily large k. For instance the previously delicate half-integer family (40,54,68) now follows immediately. No triangular-number or square-packing constraint on k is needed here.

**Corollary 2 (whole interval of fractional occupancies and ceilings).** Whenever r>=q, 2h<=L, and either r-q != 1 or B=0, H3 holds. This includes all remaining h>0 for even c satisfying r>=c/2 and 2h<=L. For odd c it includes all except the single-leftover-axis condition B>0. These are parameter inequalities, not finite tests.

## 4. Exact joint full receiver + extra crossings

**Theorem B (hybrid).** Take disjoint owner groups S,T (sizes s,t, s+t<=min(a,b)), and disjoint further subsets U_j (sizes u_j), all labels distinct. On T prescribe distinct lambda_i. Select N ordered non-diagonal crossing tests F(x_i,y_l) within the U_j (any subset). Suppose coordinate squares of sides t,u_1,...,u_v can pack disjointly in the (a-s)x(b-s) rectangle, with side-t square fixed as its leading corner (permuting residual coordinate axes is harmless). Write U=sum_j u_j and suppose
    U <= (a-t)(b-t)-s,      R>=s+t+U.
Then the exact generic rank of the joint map on D_S
    F -> ( [(lambda_i F mod K_i)_(i in T)], (F(x_i,y_l))_selected )
into Q_T x C^N equals
    min(d(s), tL-E+d(t)+N).                         (3)
Here each receiver subset may be only a suffix of its owner's actual receiver group. Unlike a naive sum of local ranks, (3) accounts for dependence on the SAME sender space. The full receiver and extra squares need only be disjoint in cells, not disjoint on both axes.

Proof. Lift to pairs (F,H), with F vanishing on S directions and H-lambda_i F vanishing on T directions, F,H satisfying all radial conditions, F satisfying the selected crosses. Projection of the relation space to F has kernel the F=0 subspace of dimension d(t). Before extra labels and other radial pairs, fix S,T to distinct matched coordinate directions. As all lambda_i are distinct, F is free in its (a-s)x(b-s) rectangle except its T square is zero (both diagonals and crosses); H fixed on T rows/cols, otherwise free in its (a-t)x(b-t) rectangle except the s sender diagonals. The initial pair space has dimension
    P0=(a-s)(b-s)-t^2+(a-t)(b-t)-s.
By the specified packing, the U extra F diagonal evaluations and N extra F cross evaluations are independent on the allowed F space: at the coordinate packing their products are distinct allowed cells. The U extra H evaluations are independently surjective on the free H-only space for generic factors, by the scalar rank-one evaluation argument and the bound U<=(a-t)(b-t)-s. These are two nonempty Zariski opens on the same freely varying extra pairs after S,T are fixed, so they meet. First enforce F conditions, and then use the H-only freedom to enforce H radial evaluations. This drops dimension by 2U+N exactly. The coordinate packing witness is not asserted to be in general position; the rank opens also intersect the full generic direction open (every <=a x- and <=b y-directions independent). This avoids an invalid general-position inference from a repeated-axis packing.

Add N0=R-s-t-U remaining genuine radial labels, evaluating BOTH F,H at each freely generic actual pair. If all evaluations have rank two, final relation dimension is
    P0-2U-N-2N0=2E-(s+t)L+s(s-1)-N.
As in the previous pencil theorem, at the first rank-one evaluation phase the identity FH'-F'H=0 holds as a polynomial in the two independent vector variables. If F is not identically zero on the current space, unique factorization gives a common coprime ratio H/F=P1/P0 with bihomogeneous factors of common bidegree (u,v), each <=1; all pairs have form (P0 Q,P1 Q). If (u,v)=(1,1), space has dimension <=1 and a remaining evaluation kills it. If (1,0) or (0,1), the two independent linear factors on one axis and shared linear factor on other would require all R labels to lie in the union of a codimension-two subspace on one axis and hyperplane on the other; general position permits at most a+b-3 labels, contradicting R>=L. This exclusion holds uniformly for adaptive factors. If (0,0), constant ratio kills all T directions except possibly one, since weights distinct; surviving space dimension <=d(s+t-1)<=d(t). The F=0 case also leaves at most d(t). Rank zero evaluation means the current space is zero. Therefore final dimension equals max(0,d(t),2E-(s+t)L+s(s-1)-N) by dimension lower bound and the F=0 family. Projection gives (3), with d(s)=0 case immediate. This proof explicitly treats a rank drop before the last radial addition; if the first drop could only occur after the last, the rank-two formula already applies. QED.

The same statement holds for any choice of selected crossings, including partial stars. In particular the local rank is generically maximal even if s+t+sum u_j exceeds a, provided cell packing and H-free condition hold.

## 5. Universal balanced hybrid bound, and singleton improvement

For original h>0 use q groups of size k (small), r of size k+1 (big). Write
    p=k(k-1), D=p+h, B=[k(k+1)-L+h]_+, Q=max(k(k+1),L-h).
Demands are D,B; capacities p,Q. The previous full-only bound is
    rho <= old=(q-x)h+x([D-Q]_+ + [B-p]_+),  x=min(q,r).
For q>=2 define u as the largest integer satisfying
    0<=u<=min(k,b-2k-1),   u(u-1)<=[p-B]_+.
Write w=u(u-1). The maximum exists (u=0), since b>=a>=2k+1. Then
    rho <= hybrid=(q-x)h+x([D-Q-w]_+ + [B-p]_+).     (4)
For q=1 use the old bound.

Construction: index small senders S_j, big senders T_j. Each full big receiver T_j for j<x receives S_j with distinct weights. Use a cyclic shift of all small receiver indices: S_(j+1 mod q) receives S_j on its suffix of u owners if j<x, or on ALL k owners otherwise. In the first case its prefix of k-u owners receives a big sender; use a rotation T_(j+1 mod r) to label these big senders (for r=1 rotation is identity, no self since receiver small). For j>=x up to r-1, big receiver T_j receives T_(j+1 mod r) on all its owners. Such extra big receivers occur only for r>q>=2, where 2(k+1)<=a and the rotations have no fixed points.

The big prefix stars offer p-w crossings, involving that big sender and possibly the later small sender. Their diagonal rank is min(B,p-w)=min(B,p) by definition of w. Big senders assigned big receivers are fully corrected by distinct-weight full transfer, since B<=Q. For small matched sender, the full big receiver and selected crossings in the small suffix jointly have rank min(D,Q+w) by Theorem B: t=k+1, s=k, additional subset size u. The two squares fit side-by-side since b-k >= k+1+u and a-k>=k+1. H-free condition (a-k-1)(b-k-1)-k>=u holds for u>=1 and k>=2 by these same inequalities; if u<=1 there are no crossings and use the full-only theorem. k=1 likewise has no extra crossings. Small unmatched sender has p crossings on an entire small receiver. Order all big senders before small senders. The big prefix stars only see that big sender and possibly a later small sender; the small suffix crossings see only their assigned small sender; full big receiver rows see only their assigned sender. Thus select triangular minors of the indicated exact diagonal ranks, giving (4). All local rank opens meet jointly. No claim that the selected rank equals the entire first-order rank.

The joint result (2),(4) is stronger than (2) alone in some odd-c singleton cases: e.g. (11,22,23), old=66, pair=3, hybrid=0. It also yields an improved universal upper bound at many nonzero residuals.

## 6. Reserve equal-weight classes in receivers: arbitrary packet routing

Now suppose c is even, 0<r<=c/2, h>0, d(2k-1)=0, k>=2. Use c/2-r LOW pairs (1,2k-1) and r HIGH pairs (1,2k); total n owners. Each large group has zero initial kernel since d is nonincreasing. Each singleton source has demand d1=E-L. A low receiver has capacity (2k-1)L-E=d1-2h, a high receiver has capacity 2kL-E=d1+L-2h. The low deficit is 2h, high surplus L-2h. Both types exist when 0<r<c/2.

In each high receiver, give its own main singleton source a weight vector whose repeated value classes have sizes g_j>=2 (remaining weights singleton and distinct from these). Reserve internal crosses within each repeated class. Require
    sum g_j <= 2k, sum g_j(g_j-1) <= L-2h,
    d(2k+1-g_j)=0 for all j.
The previous exact weighted transfer formula with s=1 proves injection of EACH high singleton into its own full receiver quotient: F=0 dimension d(2k)=0, constant-ratio obstruction <=max_j d(2k+1-g_j)=0 (also singleton classes), expected pair dimension 2h-L+sum_j g_j(g_j-1)<=0. A crossing inside a repeated class sees ZERO contribution from the high main source. Give those owners a second perturbation coordinate towards any chosen low singleton source, with distinct extra weights within that class; both ordered crossed functionals now test only that low source (scaled by a nonzero weight difference). The high full quotient may see the low source too; place every high singleton before every low singleton so this is upper triangular.

Assign EACH reserved class to at most one low source. A low source receives its own distinct-weight full low receiver plus crossings from all classes assigned to it. Require the squares of sides 2k-1 and all assigned g_j to pack disjointly in (a-1)x(b-1), and sum assigned g_j <=(a-(2k-1))(b-(2k-1))-1. This is exactly (3) with s=1; it applies even if the classes are from several high receivers. Each low source has exact diagonal rank min(d1,d1-2h+sum assigned g_j(g_j-1)). Extra H radial labels of a class are genuine original factors. Therefore
    rho <= sum_LOW [2h - sum_assigned g_j(g_j-1)]_+.  (5)
This is a new general arithmetic packet certificate; it allows many low sources per high receiver and many high receivers per low source, without pretending full receiver maps to the same sender are independent. Remaining constraints are explicit packing and multiplicity inequalities, not a finite bound on a,b,c. It does NOT assert such assignments exist everywhere.

### Simple sufficient gate and infinite perfect quarter family

In particular suppose an integer g satisfies
    2 <= g <= 2k,   2h <= g(g-1) <= L-2h,
    b>=2k+g, d(2k+1-g)=0,
    g <= (a-(2k-1))(b-(2k-1))-1 .
Use one reserved class in each of min(r,c/2-r) high receivers, assigning it to a different low sender. The horizontal packing is valid since a>=2k+1 and both sides fit vertically. Unmatched high receivers need no repeats. Then
    rho <= 2h [c/2-2r]_+.                           (6)
For r>=c/4 this proves H3. It includes quarter occupancy n/c=k+1/4 when the conditions hold. It does not require (2) or (4) to vanish.

Explicit unbounded perfect family, for EVERY integer k>=5:
    a=4k+1, b=2k^2-6k+1,
    L=2k(k-1), c=4b-L=6k^2-22k+4,
    n=(4k+1)c/4.
Here a<=b, b<c<(a-1)(b-1) by expansion (b-a=2k(k-5)>=0, c-b=4k^2-16k+3>0, and (a-1)(b-1)-c=4kb-4k-4b+L>0). c is positive divisible by 4. n(L+c)=abc exactly since L+c=4b; E=(k+1/4)L and h=L/4. A high repeated class of size g=k has g(g-1)=L/2=2h=L-2h. d(k+1)=[k(k+1)-3L/4]_+=0 for k>=5, so d(2k-1)=0 as well; all side and H-free conditions hold. Therefore pair each of the c/4 low senders to a distinct high repeated class and (5) is zero. All k>=5 are covered without numerical seeds. The first triple is (21,21,44), n=231 (actual block checked in GF(1009)); all dimensions and k grow without bound. This is an example of an infinite perfect family with quarter occupancy, not a claim of novelty against every previous proof in the literature.

## 7. Validation and scope

Original literature reconfirmed: Shmuel Friedland, On the generic and typical ranks of 3-tensors, https://arxiv.org/abs/0805.3777 ; Abo--Ottaviani--Peterson, Induction for secant varieties of Segre varieties, https://arxiv.org/abs/math/0607191. The official residual child statement was checked as above. Earlier local proof files h3_full_receiver and h3_primal_cross were re-read in detail; this builds on their established formulas and not on re-proving former special cases. The attached proof relies on these two predecessor documents, included in the archive as references. No exhaustive independent novelty audit or formal Lean verification.

check.py: 150 hybrid local actual factor controls (63 above full-only rank, 89 with s+t+sum u_j>a), 100 exact two-axis mixed actual controls, 12 literal full-size balanced hybrid profiles checking the proven upper bound, one perfect quarter actual four-axis block retaining all original radial conditions, and 1,000 exact arithmetic family checks. GF(1009) tests verify witnesses in these finite cases; the general proofs are above, not inferred from these checks.

census.log: fixed finite range 4<=a<=32, a<=b<=60, b<c<=400, c<(a-1)(b-1), 354095 strict formats, 344090 outside uniform-prefix sufficient gate. Among those, prior full-only one-to-one bound proves 2531; pair bound (2) proves 6666; hybrid (4) proves 6196; minimum of these three proves 6743, adding 4212 beyond the immediate predecessor's particular sufficient bound (not necessarily globally new formats). The half-integer sector has 1645 checked non-prefix formats, 1171 beyond old bound. Combined bound improves over old on 105631. quarter_census.log adds simple gate (6), improving the previous combined bound on 12106 formats and proving another 156 beyond these three bounds, for 6899 residual formats by the four methods (plus 10005 prefix formats). These are proof-gate counts only, not the count of globally new or previously unsolved formats. The larger packet theorem (5) can give more routes than the simple census gate.

Remaining unrestricted H3: in particular generic low/high fractional budgets cannot always be matched by the explicit packet conditions. Multiple whole-receiver maps on the SAME sender and simultaneous full-quotient routing with arbitrary nonintegral capacities remain unproved. A positive bound does not show actual defect. The prior methods should remain in use (including ghost completion and other axis orientations), taking minima rather than treating these bounds as exact global rank. No claim of full H3 or official submission.
