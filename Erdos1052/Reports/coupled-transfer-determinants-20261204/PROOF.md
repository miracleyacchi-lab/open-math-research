# Erdős 1052 — coupled two-source transfer determinants and simultaneous divisor packing

2026-12-04 JST. M = mathematical derivation, C = executed arithmetic regressions, P = Lean helpers pending exact CI, O = original H2 OPEN. No absolute bound on a,e,X is asserted.

## 1. Domain and provenance

Use the exact FiveSupport balance
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where P is a finite set of distinct ordinary primes outside {2,5}, a,e>=1. Ordinary prime valuation one gives unique supply and decreasing child labels, hence disjoint complete descendant trees of the ordinary source roots D2,D5. Write h_v=v2(p_v+1), w_v=v5(p_v+1), X=v5(2^a+1)+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h, alpha=log2 5. Exact cancellation gives 2^Y<5^X<2^(Y+1), X>=1. In particular F(S)=prod_(p in S)(1+1/p) is <2 for any ordinary subtree collection. Also 2<alpha<7/3 (2^7>5^3).

Original H2 unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Exact saved type re-read at ../../Research/legacy/phase9/target_H2.txt, blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Goal uniform absolute a bound. Starting ledger b31ad3c14354c14518c0f2ed598fa48c7035f64c (1941 lines). LEDGER_SOURCE, VERIFICATION, active imports, previous order-weighted-resultants, distinct-level, all-divisor packing, all-packet cuts, signed primitive packet charges and earlier joint-budget/transfer records consulted. Particularly [primitive-signed-charge](../primitive-signed-charge-20261204/PROOF.md), Section 6, supplies the optional inherited odd-e refinement. The grouping identity and pure-packet leaf method are inherited and rederived where needed. The new step is the coupled integral determinant budget across BOTH sources, including explicit control of negative residuals and adaptive multi-prime grouping. This is a targeted audit, not a line-by-line reproof of the full archive or a literature-priority assertion. Public problem https://www.erdosproblems.com/1052 and Formal Conjectures still open; Subbarao--Warren 1966 DOI 10.4153/CMB-1966-018-4, Graham 1989 squarefree odd part are background. No new external analytic theorem is required.

## 2. Paired groups with several independently chosen exponent primes

For beta=2 or5 write the corresponding exponent n=b*u with b a power of two, u odd. First suppose u>1. Choose any nonempty subset S of the distinct primes of u containing its largest prime. Put k=|S|, P_S=prod_(q in S)q, r=omega(u), T=tau(u). Start with all primitive factors Phi_(2bd)(beta), d|u. These are Phi_(2d)(beta^b). For each selected q^j||u pair the exponent-coordinate choices 0 and1; keep each coordinate choice 2,...,j as a singleton. For each unselected prime retain all choices. The elementary identity
Phi_(2d)(x) Phi_(2dq)(x)=Phi_(2d)(x^q) for q not dividing 2d
merges the chosen pairs. Applying this independently in all selected coordinates is valid since the remaining radical is coprime to each paired prime. Each group contains at most 2^k original primitive factors. Every group is
Q=Phi_(2d')(beta^B), D=B phi(d'), M=B*d'/rad(d'),
where B=b times the product of the paired primes in that group and d' contains the actual singleton-coordinate powers. Set f=Q/beta^D. The groups partition beta^n+1, degrees sum n, and ordinary-root forests of distinct groups are disjoint by unique ordinary supply.

Exact number of groups:
G=prod_(q^j||u,q in S) j * prod_(q^j||u,q notin S)(j+1) >= T/2^k.
Each effective base M is a multiple of b P_S, and each M occurs at most 2^r times. Indeed at a selected q its exponent in M/b is 1 for the paired choice and also for singleton choice2 (if present), and j'-1 for singleton j'>=3. At an unselected q its exponent is 0 for choices0,1 and j'-1 thereafter. Thus the exact number of distinct M's is
J=prod_(q^j||u,q in S) max(1,j-1) * prod_(q^j||u,q notin S) j.

Write R=rad(d'). Mobius inversion gives f=prod_(l|R)(1+beta^(-M l))^mu(R/l). Since M>=3 and x=beta^-M<=1/8,
6/7 <= f <= 7/6, |log2 f| < 2 beta^-M, and if f<1 then 1-f<2 beta^-M.
For the first bound use finite products of factors in [1-x^l,1/(1-x^l)] and sum_(l>=1)x^l<=1/7. For the logarithm use ln2>2/3 and sum log(1+x^l)<=x/(1-x). Thus for the ENTIRE partition
sum_groups |log2 f| < Delta_beta=2^(r+1)/(beta^(b P_S)-1).
The sum is over all actual groups, with arbitrary multiplicities, and the bound uses their effective bases being positive multiples of b P_S. Because S contains the largest prime q, r<= (q-1)/2. The function 2^((q+1)/2)/(beta^(bq)-1) decreases as odd q increases by 2. Therefore Delta_2<=4/7 in general, <=4/63 when b>=2, and Delta_5<=1/31. In particular Delta_2+Delta_5<1 always, and <1/10 when a is even. These uniform negative-error budgets are the reason for the pairing. If u=1, use the sole full-source group with f=1+beta^-n>1, and take its negative-error budget zero; no paired counting lemma is needed there.

## 3. Exact coupled determinant theorem (all parities)

For a binary group use Q F=2^H5^W with W including direct 5 factors. Its vector is (x_i,y_i)=(W,D-H), with x_i>=0. For a five group use Q F=2^H5^W with H including direct 2. Its vector is (z_j,h_j)=(D-W,H). Its residual ratio is 2^h_j/5^z_j. Here h_j>=1 and z_j>=1 for every paired group: Q>2 and hence there is an ordinary root; if z<0 then ratio>=10 but fF<7/3. If z=0 this ratio forces H=1 and no direct2, with exactly one ordinary leaf p=2*5^D-1; this gives f=2-5^-D>7/6, impossible. For a sole five-source group its vector is (X,Y+1) and z>=1 directly.

Exact global sums:
sum_i x_i=sum_j z_j=X, sum_i y_i=Y, sum_j h_j=Y+1.
Define eps_i=alpha*x_i-y_i=log2(f_i F_i) on the binary side, eta_j=h_j-alpha*z_j=log2(f_j F_j) on the five side. Their combined total is EXACTLY 1. Negative residuals have magnitude <= |log2 f| because F>=1, so
sum eps_positive + sum eta_positive < 1+Delta_2+Delta_5
when paired groups exist; non-strict <= in the trivial no-pairing case.

For all pairs, determinant D_ij=x_i h_j-z_j y_i satisfies
sum_(all i,j) D_ij = X(Y+1)-XY=X.
Restrict to I_+={i:x_i>0,eps_i>0}, J_+={j:eta_j>0}. For these pairs,
D_ij=x_i eta_j+z_j eps_i>0.
It is integral and divisible by gcd(x_i,z_j), so D_ij>=gcd(x_i,z_j)>=1. Summing the positive pairs and using each selected coordinate-sum <=X gives
**|I_+| |J_+| <= sum_(I_+,J_+) gcd(x_i,z_j) <= sum_(I_+,J_+) D_ij < X(1+Delta_2+Delta_5) < 2X.** (1)
If a is even, this is <11X/10. When there are no negative residuals, the same argument gives <=X. We do not assume all individual determinants are positive: the estimate controls precisely the positive-positive subset using the bound on total negative residuals. No assumption on root counts, forest depth, leaf count, multiplicities, or X. In the sole-source groups the strict <2X still holds, and <11X/10 if a even.

## 4. Negative residual capacity and finite arithmetic filter

In a binary group with eps<0, f<=T=5^x/2^y<1, f>=6/7. Thus 1-T>=2^-y>1/(2*5^x), while 1-T<=1-f<2*2^-M. Consequently alpha*x>M-2. In particular negative binary groups are charged (x>0) and
**sum_(eps<0)(M-2)<alpha X<7X/3.**                         (2)
When b>=2, M>=2P_S and P_S>=3, each such x>P_S/2. For general b>=1 each x>P_S/7. On the five side eta<0 gives 1-2^h/5^z>=5^-z and <2*5^-M; since z integer, z>=M. Thus
**sum_(eta<0) M<=X.**                                       (3)
These are actual sums over negative groups, not claims that a negative group is impossible. In particular their cardinalities are at most 7X/P_2 and X/P_5, respectively (binary sharper 2X/P_2 when a even).

A more precise exact computable filter: sort the multiset of M's of the binary grouping increasingly. Let B_-(X) be the largest count whose initial prefix has 3 sum(M-2)<7X. Sort the five grouping's M's and let F_-(X) be the largest count whose prefix has sum M<=X. Equations (2),(3) imply actual negative counts <= these capacities. They can be computed from the prime factorizations of a,e and chosen S_2,S_5, without factoring 2^a+1 or 5^e+1. This is a necessary filter, not a sufficiency criterion.

## 5. Pure binary groups: a forced leaf, no extra parity hypothesis

A group with x=0 has no direct5 and every row has w=0. Its ratio T=2^-y lies in [6/7,7/3), and hence is 1 or2. The case T=2 has eps=1. There is at most one such group in the entire partition because total positive residual mass in (1) is <2.

If T=1, then f<1 since the group is nonempty and F>1. Put x0=2^-M<=1/8, S0=x0^3/(1-x0^2). Separate the first Mobius factor:
f=(1+x0)^mu(R) E0, E0 in [1-S0,1/(1-S0)]
because all other exponents l are odd >=3. The positive leading sign gives f>1 (S0<=x0/63), hence mu(R)=-1. Therefore
(1+x0)(1-S0) <= F=1/f <= (1+x0)/(1-S0).
The upper bound is <1/(1-x0), since S0<x0^2. The lower bound is >1/(1-2x0/3): indeed (1+x0)(1-2x0/3)>=1+x0/4 and S0<=x0/63, giving product >1. Thus
**1/(1-2x0/3)< F <1/(1-x0).**                              (4)

Every leaf of a pure forest is a Mersenne prime 2^h-1, h prime. By the upper bound on F each h>M. Partition the forest into paths from distinct leaves by retaining one child at each nonleaf. Parent labels >=2p-1 imply the path abundance is <=(p+1)/(p-1)=1/(1-2^(1-h)); the product over all paths is <=1/(1-sum_leaf 2^(1-h)). All h>M>=3 are odd and distinct. If M is odd, every h>=M+2, so sum<=2x0/3 by a geometric sum, contradicting (4). If M is even but h=M+1 is absent, the sum is <=x0/3, also impossible. Thus a pure zero-residual group forces M even and its actual leaf **2^(M+1)-1 prime**. For each M there can be at most one such group by disjointness. This proof works for any number of vertices or branches and all exponent parities. It rederives the earlier forced-leaf idea for the multiple-coordinate grouping.

Let G_2 be binary group count and J_2 the exact number of distinct effective bases from section 2. At most 1+1_(b2 even) J_2 groups have x=0. Hence binary charged count at least
C2=max(1,G_2-1-1_(b2 even) J_2);
the additional 1 uses sum x=X>=1. Charged groups cannot have eps=0 by unique factorization. All five groups have z>=1, so eta cannot be zero either. Consequently
**[C2-B_-(X)]_+ [G_5-F_-(X)]_+ < 2X**                       (5)
for all exact balances with both odd parts >1. When a even the right side can be replaced by 11X/10. Here [t]_+=max(t,0). This is a fully explicit necessary integer filter from both exponent factorizations and actual X; optimize over ANY chosen nonempty subsets including the largest exponent primes. For odd a, C2>=G_2-1 with arbitrary multiplicities. For an odd-part-one source use its sole positive charged vector directly in (1), and no formula for J of a paired partition is required.

## 6. Near-product divisor bound for squarefree odd parts (all parities)

Suppose the odd parts u,v of a,e are squarefree, both >1. Let T2=tau(u)=2^r, T5=tau(v)=2^t, k2,k5 numbers of selected exponent primes, P2,P5 their products. Then G2=T2/2^k2, G5=T5/2^k5 and J2=1 because all effective bases in each side are the same. Thus C2>=G2-2, for either parity of a. Equations (1)--(3) give
**(G2-2-7X/P2)_+ (G5-X/P5)_+ < 2X.**                       (6)
If G2>=4, assume X<=P2 G2/28 and X<=P5 G5/2. The two factors on the left are >=G2/4 and >=G5/2, respectively. Hence X>G2 G5/16. Contraposition gives the unconditional lower bound
**X>min(P2 G2/28, P5 G5/2, G2 G5/16).**                    (7)
If P2>=T5 and P5>=T2, the minimum is the product term (use k5>=1, so 16*2^k5>=28), yielding
**X> 2^(r+t-k2-k5-4).**                                    (8)
The hypotheses here are on the actual odd-part factorizations and chosen prime subsets, not an assumed X upper bound.

For a completely explicit selection take k2 minimal positive integer with (r+1)^k2>=2^t, and k5 minimal positive integer with (t+1)^k5>=2^r. If 2k2<=r and 2k5<=t, choose the k2 largest primes of u and k5 largest primes of v. Ordered odd primes obey q_i>=2i+1, so these primes are >=r+1 or >=t+1 respectively. Hence P2>=T5, P5>=T2. Include G2>=4 when applying (8). In particular for r,t tending to infinity with their ratio bounded above and below by positive constants, these conditions hold eventually, k2+k5=o(r+t), and every such exact solution necessarily satisfies
**log2 X >= r+t-o(r+t)**, or X>= (tau(u) tau(v))^(1-o(1)).
This is a nearly multiplicative joint lower bound, unlike separate bounds in each tau. It does not show that a or e is bounded because the odd parts themselves can grow faster than the divisor counts. If r=t=20, k2=k5=5, (8) gives X>2^26=67108864, only an illustrative necessary bound, not an example of an actual solution.

## 7. Inherited odd-e refinement for arbitrary multiplicities

For original odd-e H2 use inherited a=2s, s odd>1, 3-free D2, and the signed primitive packet count in Section6 of ../primitive-signed-charge-20261204/PROOF.md (whose full original proof was read, not re-formalized). With r=omega(s), T2=tau(s), U=tau(s/rad(s)), at least 2T2-r-U >=T2 signed primitive packets are charged: inherited pure exception Z<=U-1 and charged packet count >=2T2-r-1-Z; T2-U>=r follows by expanding products of multiplicities. The grouping contains at most 2^(k2+1) signed primitive packets per group. Thus one may replace C2 by max(C2, ceil(T2/2^(k2+1))) in (5). With T5=tau(e), a even and b2=2, we obtain
**(T2/2^(k2+1)-2X/P2)_+ (T5/2^k5-X/P5)_+ < 11X/10.**     (9)
In particular
**X>min(P2 T2/2^(k2+3), P5 T5/2^(k5+1), 10 T2 T5/(11*2^(k2+k5+3))).** (10)
If P2>=T5, P5>=T2, the third term is the minimum. This improves (8) in the inherited odd-e domain and also covers non-squarefree exponents. No new proof of the prior signed-packet theorem is counted. For r=t=20 squarefree in the odd-e branch, this gives X>(10/11)*2^27, hence X>=122016117. The main all-parity theorem (1)--(8) does not rely on the signed theorem.

## 8. Executed regressions and formal status

Both audit scripts were each executed twice in the JavaScript runtime, identical JSON results. Read-back exact blobs:
- audit.mjs, commit 96fb09e7226cd81d4d372a8619f6b31b2df68c83, blob f23925037b3e11314998def9731eec1a92019aca; verification.json, commit 3d7f5769eee3e24566253532a052b1e76f68122d, blob 8a61d0f58b8e2ccd16b33231ee2369c73d36ab3a. 286 group partitions,711 exact grouped factors and degree identities,376 multiplicity controls,702 normalized envelopes,280 geometric budgets,19656 negative lattice controls (21 negative binary hits, ZERO negative five hits in this small sample),1800 abstract paired profiles,34119 total pair determinants,13534 positive determinants/gcd divisibilities,1807 exact positive budgets,132 exact 1.1 budgets,1380 negative capacities,10000 inherited-count arithmetic controls,3 genuine known exact FiveSupport balances (a,e)=(2,1),(6,1),(18,4), 10 actual partitions,7 actual coupled controls,30086 selection controls.
- pure_audit.mjs, commit b79d7437c7f2290db17d05fa32fa8d35ba1f2fac, blob 62004c4851269430fbf7034c1825fb4869cb108f; pure_verification.json, commit db41128d7fcc0cbd11cecb87fb1ddb0f8e672276, blob be2fba5d80659dbb68df0ed14dfacbee4b64450e. 25000 exact rational pure-gap cases and each corresponding sign/upper/lower comparison,2200 group multiplicity profiles,47628 distinct effective exponent vectors counted,17490 triggered all-parity threshold controls,30000 selected prime product thresholds,510 forced-leaf arithmetic controls. Counts overlap; abstract integer profiles and local/group controls are not actual H2 solutions. The negative-five theorem is symbolic; the finite audit had no such hits. No extrapolation from tests.

Reproduce:
node audit.mjs > /tmp/coupled.json
cmp verification.json /tmp/coupled.json
node pure_audit.mjs > /tmp/pure-coupled.json
cmp pure_verification.json /tmp/pure-coupled.json

Local command-v lean/lake absent. Four arithmetic-only Lean helpers at ../../../ResearchVerification/Erdos1052/CoupledTransferDeterminant.lean, source commit 6d227a9c4fe0638dbc8cc80570f98232329a4568, exact blob a10f6b9195c8dd13c1a596cfcac16bf7a7d0209f. Imported at commit 71c34d303fee4efd6bf74b02ec302238d1f940fd (root blob 2b9cbcf052c639ea43115a14f4bdb92f19365ec3); current CI status must be checked independently. No claim of formalizing the forest/grouping theorem, full H2, or new kernel acceptance before exact CI succeeds. Prior modular-word run 47289919582 at 7c13b64bb05c1549536f169e99c872039433949b was checked and completed success; that is a previous result, not today's new theorem.

## 9. Remaining target

The joint estimate is valid for arbitrarily large X. It eliminates some joint low-transfer regimes that separate divisor counts did not eliminate, in particular simultaneous large squarefree radicals when actual X is too small relative to their divisor-count product. It does NOT exclude both exponents with very few prime divisors, e.g. a=2s with s prime and e prime, nor generally large X, pure dyadic a, or diffuse binary forests at bounded X. No absolute upper bound on a,e,X, no complete proof of original H2/#1052, no official submission, no old-repository write, no assignment/lease change. Further work must obtain a uniform restriction on actual transfer or those residual regimes, not assume it.
