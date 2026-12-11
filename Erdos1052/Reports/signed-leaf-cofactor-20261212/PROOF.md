# Signed-source quadratic norm and two-level nonleaf obstruction

2026-12-12 JST. Status M/C/O: paper-level mathematical deductions and executed finite arithmetic regressions; original H2, its two R2 children and Erdős #1052 remain open. New scope includes general UPN with a=v2(n)=2s, odd s>=3, arbitrary repeated odd bases. Exact single-five E has stronger explicit constants. Starting research ledger blob 161ae744f413b036d8c195ed3d247c83d292b464. Read prior ancestor-cofactor-leaf-20261211, odd-rank-absolute-count-gap-20261211, and targeted older ledger entries on signed factors/resultants. The quadratic-norm leaf bound and signed-half consequences below are the new deductions; the ordinary forest setup, sign factorization, ancestor cofactor identity mechanism, and elementary prime counting are inherited or standard. No world-priority or exhaustive archive/competing-tree audit. Exact R2 definition from prior successful read f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 retained; prior live official fetch returned 429, not repeated here. No official target or assignment change.

## 1. Setting

For any UPN n, product_{r^f||n}(r^f+1)=2n. Let a=v2(n)=2s with odd s>=3, t=(s+1)/2, and
 S_eps=2^s+eps*2^t+1, eps=+1 or -1.
Then S_+S_-=2^a+1 and gcd(S_+,S_-)=1 (odd factors with difference 2^(t+1)). Treat 2 and ALL odd primes having exponent>=2 in n as hubs; other odd primes are ordinary (exponent1). The ordinary supply equation gives unique incoming supply, and the ordinary-child relation q|p+1 strictly decreases. The binary-source ordinary forest is thus partitioned between the two signed factors, with disjoint ordinary roots and descendants. Every leaf has p+1=2^h D, D odd hub-smooth; every internal row has p+1=2^h D J with J product of immediate ordinary children. Let G be the product of all odd hub factors supplied by the binary source and its ordinary descendant forest, counted with multiplicity, and W=log2 G. In exact single-five E, G=5^X, X<=e. No assumption on other sources, hub sizes, hub count or number of ordinary leaves.

Every odd prime divisor of 2^a+1 is 1 mod4 because its order of 2 has 2-part 4. Thus every binary true ordinary root has dyadic height 1. A true ordinary leaf has p=2D-1, D>1. If one signed factor has exactly one nonleaf ordinary true root p, then C=S_eps/p is a product of hub factors and the other ordinary true roots, all of which are leaves. C is odd, C=1 mod4, and
 log2 C<=2W.
Indeed direct hub factors cost their log mass, and a true leaf log2(2D-1)<1+log2 D<2log2 D. In exact E each such leaf has D=5^w,w>=1, so sharper log2 C<=4X. These bounds use the actual cross charge, not the number of true leaf roots.

## 2. New signed polynomial leaf-divisor lemma

Let C>=1 be an integer, D>=1 odd, h>=1, and x=2^h D-1>=3 prime. Assume x|S_eps+C. Put V=log2 D. Then
 h<=22+8log2 C+2V+4sqrt(t V). (1)

Proof for C>1: F(Z)=Z^2+2eps Z+2(C+1) satisfies F(2^t)=2(S_eps+C). In four equal half-open intervals, apply pigeonhole to fractional parts of 0,t/h,2t/h,3t/h,4t/h. Subtract two in the same interval to get 1<=k<=4, l>=0, r=kt-lh, |r|<h/4 and l<=4t/h+1. Since 2^h D=1 mod x, the integer polynomial G0(Z)=D^l*2^max(0,-r)*Z^k -2^max(r,0) satisfies G0(2^t)=0 mod x.
Let alpha,conj(alpha) be the two roots of F, alpha=-eps+i sqrt(2C+1), |alpha|^2=2(C+1). The norm R=G0(alpha)G0(conj(alpha)) is an integer. Its divisibility by x follows by reducing G0 modulo F to A+B Z and writing R=A^2-2eps AB+2(C+1)B^2; modulo x this equals G0(2^t)*G0(-2eps-2^t). If R=0 then alpha^k rational, so alpha/conj(alpha) is a root of unity. Its sum with its inverse is -2+2/(C+1), a rational algebraic integer, hence an integer, impossible when C>1. Therefore 0<R, x|R. Triangle inequality gives
 log2 R<=2+2lV+2|r|+k log2(2(C+1)).
Since log2 x>=h+V-1, we obtain h<=6+2V+8log2(2(C+1))+16tV/h. Solving this quadratic inequality and using 2(C+1)<=4C gives (1).

If C=1, S_eps+1=2(Y^2+eps Y+1), Y=2^(t-1). This quadratic factor divides Y^6-1. If D>1 write 6(t-1)=kh+r,0<=r<h. Then x|2^r-D^k. The difference is nonzero because either k=0,r>0 or D odd>1,k>=1. Since 2^r<x, divisibility forces D^k>x>2^h, hence h^2<6(t-1)V. This proves (1). If D=1, x Mersenne prime implies h prime and ord_x(2)=h. For h>3, ord_x(Y) divides both h and 6, so Y=1 mod x, inconsistent with x|Y^2+eps Y+1. Therefore h<=3, again (1). No external Diophantine approximation theorem is used.

## 3. Sharper pure bound for signed cofactors (new)

If D=1 and C=1 mod4, then
 h<=2+log2(C+2). (2)
For h=2 trivial. Otherwise h odd prime>=3. Suppose 2^(h-2)>C+2. Let r=s mod h, u=t mod h. Then x|R0=2^r+eps*2^u+C+1, 2u=r+1 mod h. In plus case r=u=h-1 impossible by this congruence, so 0<R0<=3*2^(h-2)+C+1<x. In minus case -x<R0<x, hence R0=0, 2^u-2^r=C+1, u>r. Since v2(C+1)=1, r=1; 2u=2 mod h forces u=1, contradiction. This proves (2).

## 4. Explicit binary exponent bound (new)

Assume one signed factor has exactly one nonleaf ordinary true root p. Let Z=log2 J_int, where J_int is the product of its immediate ordinary children that are themselves nonleaves. Empty product1. All remaining children are leaves. Any such leaf x divides C(p+1)=S_eps+C, so (1),(2) apply. Let U=W+1. Pure leaves have distinct prime exponents h<=4U (by log2 C<=2W and (2)); their log mass is <=10U^2 by summing all integers <=4U. Mixed leaves have V>=log2 3>1, count<=W, sum V<=W, sum sqrt V<=W by Cauchy. By (1) their combined log mass is <=16W^2+25W+4W sqrt(t). The root's dyadic height is1, its odd hub charge log<=W, so
 log2(p+1)<=Z+30U^2+4U sqrt(s).
Since S_eps>=2^(s-1), log C<=2W, we get
 s<=Z+33U^2+4U sqrt(s).
Use 4U sqrt(s)<=s/2+8U^2 to deduce
 **a<=4Z+164(W+1)^2.** (3)
No restriction on the other signed factor or the number of leaves. If Z and W bounded, a bounded. Since every odd component contributes at least one dyadic unit, omega(n)<=a+2. Classical fixed-component finiteness (Subbarao-Warren 1966, Theorem4, DOI 10.4153/CMB-1966-018-4) gives finiteness in this class even with arbitrary moving repeated odd bases. For completeness, sort the fixed number of prime-power components and take diagonal subsequences each either constant or diverging; product of abundances tends to abundance of constant core, which must be2. Any additional components have abundance>1, contradiction.

In exact E, use U=X+1. log C<=4X, pure exponents<=4U, pure log mass<=10U^2. Mixed leaf count<=X, sum V<=3X, sum sqrt V<=2X. Their log mass <=32X^2+31X+8X sqrt(t). Thus log(p+1)<=Z+50U^2+8U sqrt(s), s<=Z+55U^2+8U sqrt(s). From 8U sqrt(s)<=s/2+32U^2 get
 **a<=4Z+348(X+1)^2 <=4Z+348(e+1)^2.** (4)
This applies to either e parity and to the 8|e sibling wherever a=2s odd s>=3. If all immediate children are leaves, Z=0. For W=o(sqrt(a)) along an escape, (3)'s unsquared precursor gives Z>=a/2-o(a). Thus one nonleaf true root in a sign forces almost all its logarithmic source mass into nonleaf immediate children in the small-transfer regime. At most J such children implies one has log2 label >=(a/2-o(a))/J. This is not an unconditional transfer or J bound.

## 5. Two-level signed-half obstruction with no descendant-size bound (new)

Suppose one signed factor has at most ONE nonleaf ordinary true root, and at most TWO nonleaf ordinary vertices in its complete forest. Then
 **a<2^[1+2^24(W+1)^2].** (5)
For zero nonleaf roots, log S_eps<=2W. For one nonleaf vertex, (3) with Z=0. It remains to treat precisely two nonleaves, p the true root and v its unique nonleaf child (must be immediate since every ancestor in the path is nonleaf). All other children of p, and every child of v, are leaves.
Let A=(p+1)/v (even), U=W+1, C'=C(1+A). The preceding leaf bounds, now removing v from the product, give log2 A<=30U^2+4U sqrt(s), log2(CA)<=32U^2+4U sqrt(s). The exact identities are
 CA v=S_eps+C,
 CA(v+1)=S_eps+C'.
Assume log2 s>=2^24 U^2. Then s>=U^2, sqrt(s)>=2^23 U^2 (use 2^x>=x for x>=0), so log CA<=36U sqrt(s), log C'<=37U sqrt(s), log(C'+1)<=38U sqrt(s)<t. Consequently log v>=s-1-36U sqrt(s)>=s/2, and
 v2(v+1)<=v2(S_eps+C')=v2(C'+1)<=38U sqrt(s).
Every leaf child of v divides S_eps+C'. The general lemma (1) applies without assuming C'=1 mod4. Pure leaf exponents are distinct primes <=H=320U sqrt(s), since 22+8log C'<=318U sqrt(s). The elementary Chebyshev inequality pi(x)<=9x/log2 x for x>=16 follows from dyadic binomial-coefficient bounds theta_2(x)<4x and separating primes <=sqrt(x). Hence pure leaf log mass <=H pi(H)<=1843200 U^2 s/log2 s<s/8. Mixed child log mass <=(22+8log C')W+3W+4W sqrt(t)<=325U^2 sqrt(s). Together with dyadic height and odd charge, log(v+1)<s/8+364U^2 sqrt(s)<s/4, contrary to log v>=s/2. This proves (5) without bounding the size of v. In particular in any escaping a=2s sequence with W=o(sqrt(log a)), each sign has either at least two nonleaf true roots or at least three nonleaf vertices. If each sign has one nonleaf true root, there must be at least six nonleaf ordinary vertices in the binary forest. This strengthens the prior whole-source ancestor-cofactor obstruction, but is not a bound on arbitrary deeper skeletons, official L or K.

## 6. Application to previously studied minimal ranks (conditional on inherited certificates)

Prior odd-rank-absolute-count-gap-20261211 gives odd-e literal H2 rank r=I+4, and at minimal ranks r=22 (487 case) or34 (1951 case), I=18 or30, exactly two nonleaf true roots both binary, one in each disjoint signed packet, a=2s with s prime !=5, and at least I-2 nonleaf labels <=2^27. These prior certificates were reviewed but not rerun in this turn. For a>=2^26, both true roots have ord_p2=4s and p>=2a+1>2^27, because order4 would give excluded base5. Therefore every other nonleaf <=2^27. Their immediate nonleaf-child products are disjoint, so Z_++Z_-<=27(I-2). Applying (4) to both signs and taking the minimum yields
 **a<=max(2^26,348(e+1)^2+1512).** (6)
More precisely the additive term is 54(I-2), i.e.864 or1512. This excludes a/e^2 unbounded at minimum rank and excludes fixed-e escape at either minimum rank. It is not exclusion of the entire minimum-rank branch, since e may grow. The unrestricted H2 and both official R2 children remain open. No absolute bound on X,e,leaf count, exception count or arbitrary nonleaf count is claimed.

## 7. Verification and provenance

Actually executed local standard-library Python check.py twice after final edit, byte-identical output (check.log and check.second.log). Counts: 59 signed factorizations, 9440 pigeonhole controls, 131790 nonzero quadratic norms, 1045 divisor/norm controls, 399960 pure-divisor controls (3747 hits), 37920 degenerate mixed controls (81 hits), 1264 degenerate pure controls, 195 two-level identities, 10001 single-five and 10001 general aggregate constant controls, 6 two-level margin controls. Tests include composite synthetic leaf labels and non-UPN cofactors where explicitly allowed; they are finite arithmetic checks, not evidence of actual new UPNs and not a substitute for the proof. Code SHA256 35cf7670a361c853fd4eb8091e6b034a8121f4bb4af36ca2400d98c2ac2741b4; log SHA256 ee5088ee6a7d3797105f7e1d842d0c58914b96c8944f6fac65c86b7efe07dd0d. No Lean compile, official checker/submission, or solved node. Actual checkout storage guard not run; use small separate report, no giant ledger overwrite, no active Lean imports or official-fork edits. Sources: https://www.erdosproblems.com/1052 ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean ; https://doi.org/10.4153/CMB-1966-018-4 ; prior research paths above. No full archive reproof or literature-wide priority claim.
