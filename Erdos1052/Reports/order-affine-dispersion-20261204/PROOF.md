# Erdős 1052 — order-congruence counting of affine roots, with unrestricted root count

2026-12-04 JST. M: elementary paper proof. C: executed integer arithmetic controls. O: original H2 remains OPEN. This is not a uniform exponent cap. The new step counts the roots whose *actual local residual* is small, without assuming that all root trees have small residual, and uses the root orders to force large-residual mass independently in BOTH signed halves. In particular it applies to the single-large-prime s case.

## 1. Exact domain and provenance

Use the original H2, saved at ../../Research/legacy/phase9/target_H2.txt (blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623). In the odd-e branch, write the actual balance
    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where P is a finite set of distinct ordinary primes other than 2,5. Every ordinary prime has exactly one incoming supplier, counting both sources. Ordinary child labels strictly decrease, so the complete ordinary descendant trees of distinct true roots are disjoint. Write h_v=v2(v+1), w_v=v5(v+1). The previous odd-e results give a=2s with s odd, gcd(s,15)=1, v5(2^(2s)+1)=1, isolated five-source leaf 3. In particular the binary source has its ordinary roots in two signed factors
    B_d=2^d-chi(d)2^((d+1)/2)+1,
    C_d=2^d+chi(d)2^((d+1)/2)+1,
    chi(d)=(-1)^((d^2-1)/8),
for d|s. Here B is five-free, C contains exactly one factor 5, B_1=1,C_1=5. We use the prior proved signed transport B_d|B_t and C_d|C_t when d|t|s, and the root membership criterion: a genuine ordinary root p has ord_p(2)=4d_p for an odd divisor d_p|s, and divides its corresponding signed factor at t|s iff d_p|t. This follows from ordinary squarefreeness, the standard order criterion for 2^(2t)=-1, and the coprimality of the signed halves. In particular every binary root is 1 mod4 and has h_p=1. The prior forced-core certificates also exclude 3,5,11,17,19 as prime factors of s, and all exponent primes are 1 or3 mod8, hence s>=41 in this H2 branch. The asymptotic result below only needs s>=36. The two total five-charges on the binary side sum to X-1, where X=1+sum_D2 w.

Starting ledger blob 0b44196b3c61f8071d0f46340a84f6c5bf4c631a. Reviewed exact H2, [primitive-signed-charge](../primitive-signed-charge-20261204/PROOF.md) (d0d4802d39aef422569d100cdcaa851713fbc28a), [squarefree-signed](../squarefree-signed-20261204/README.md), [charged-core](../../Research/2026-12-02/charged-core/README.md), and [aggregate-affine](../aggregate-affine-20261204/PROOF.md) (11483b3c730edad534ae9e5ec48d38e15d2c4cc5), plus relevant ledger passages of simultaneous-compression, entropy-packet, large-target-balance, support-cuts, signed-charge-cores and pure-signed-quotient. The single-root affine representation and near-multiple divisibility estimate were already proved in aggregate-affine; they are rederived here, not counted as new. The additional step is to count small-residual coefficient pairs using the *common order divisor* M, including nonunit coefficients, and sum mass over an unrestricted number of actual root trees. The earlier simultaneous-compression theorem controls finitely many marked vertices; here the number of marks is the number of roots and may grow without bound. No exhaustive fresh reproof of every archive or literature-wide priority claim. Public #1052 and the Formal Conjectures original entry were found in web search and still list the problem as open. No new external analytic theorem is invoked.

## 2. Local affine estimate (inherited, rederived)

For each genuine ordinary binary root p, let T_p be its complete tree. Select ANY one vertex v of T_p (it need not be a leaf). Put
    h=h_v, R_p=sum_(u in T_p,u!=v) h_u, W_p=sum_(u in T_p) w_u,
    L_p=1+R_p+3W_p.
One may choose a vertex of largest h to minimize R_p. The arguments below work for any choices, independently at all roots.

Each subtree label is smaller than the product of its smooth multipliers 2^h 5^w, by induction on its size. At the selected vertex its exact label is C0*2^h-1 with C0=5^w times its ordinary child product. Moving up each ancestor edge multiplies the current affine expression by an even integer M_i>=2 and subtracts 1; M_i includes the parent's powers and the labels of the other children. Thus at the root
    p=C*2^h-D,
    1<=C<=2^(L_p-1),   1<=D<2C,   D odd.             (1)
The disjoint sibling and lower subtrees give the bound on C by 2^R_p 5^W_p<=2^(L_p-1). The recurrence for D/C increases it by 1/(M_i*C_previous); starting at <=1, the subsequent increments sum to <1 because the multipliers are >=2. The intercept D starts at 1 and remains odd. No upper bound on the length, leaf count or number of side subtrees is needed.

Let n=2s, L=L_p. The true root p divides 2^n+1. Choose j>=0 nearest to n/h, so |n-jh|<=h/2 and j<=n/h+1. Writing r=n-jh, C*2^h=D mod p implies that p divides the positive integer
    2^r D^j+C^j             if r>=0,
    D^j+2^(-r) C^j          if r<0.
It is at most 2^(jL+|r|+1) by (1). If h>=2 then p>=2^(h-1) since D<2C. Therefore
    h^2 <= 4s L+(2L+4)h.
For h=1 the inequality is automatic. Solving the quadratic coarsely and using L>=1 gives
    h<=6L+2 sqrt(sL),    log2 p<7L+2 sqrt(sL).        (2)
This inherited affine inequality is valid at every depth and for arbitrary branching.

## 3. New congruence count at any common order divisor

Let M>1 be an odd divisor of s. Consider ANY collection of distinct actual binary roots whose d_p is divisible by M. These roots all satisfy p=1 mod M. Let K>=1 be an integer with 36K<=s and 2^(K-1)<M. The subset with L_p<=K will be called low-residual solely for this calculation; there is no assumption on the other roots.

Put A=4^(K-1), and define the explicit positive integer
    o_*(M,K)=min {ord_(M/g)(2): g|M, 1<=g<=2^(K-1)}.
Every modulus M/g is odd and greater than1. Since M/g divides 2^ord-1,
    o_*(M,K)>=log2(1+M/2^(K-1))>log2 M-K+1.          (3)
For prime M and 2^(K-1)<M, o_*(M,K)=ord_M(2).

A low-residual root has at most A possible ordered coefficient pairs (C,D): there are C odd intercept choices 1<=D<2C for each C<=2^(K-1), and the sum is <=(2^(K-1))^2. For each pair, p=1 mod M gives
    C*2^h=D+1 mod M.
Let g=gcd(C,M). If g does not divide D+1 there is no solution. Otherwise divide by g and invert C/g modulo M/g. If any solution exists, all h satisfying this congruence belong to ONE residue class modulo ord_(M/g)(2), because 2 is a unit modulo the odd modulus. This treatment includes nonunit C modulo M; no invertibility of C was assumed. By (2) and 36K<=s, all possible h<=3 sqrt(sK), and each such root has log2 p<4 sqrt(sK). A fixed (C,D,h) gives a unique integer p; distinct actual roots cannot be counted twice as different roots within one triple. Hence the sum over ALL low-residual roots of the collection is bounded by
    **sum_(L_p<=K) log2 p <= A [4 sqrt(sK)+12 sK/o_*(M,K)].**     (4)
This bound is independent of the number of actual roots, their arrangement in the two halves, the total transfer X and all other forest parameters. If several disjoint packets have the same common order divisor M, the bound is shared by their union, not applied anew to each one.

For high-residual roots (L_p>K), let D_hi=sum L_p over them. Equation (2) gives
    sum_high log2 p <= (7+2 sqrt(s/K)) D_hi,           (5)
since sqrt(L_p)<=L_p/sqrt(K). The two estimates (4),(5) constrain the *actual* log mass of the roots; log mass here means sum log2 p, not abundancy or log abundancy.

## 4. Apply jointly to both actual final signed layers

For ANY prime q|s put M=q^v_q(s) and t=s/q. By signed transport and root membership, the ordinary roots of
    Q_B=B_s/B_t,      Q_C=C_s/C_t
are precisely those in the respective halves whose d_p is divisible by M. Their sets and complete descendants are disjoint. The quotients contain no direct five factor. The normalized signed factors B_d/2^d,C_d/2^d lie in [1/2,5/2] for every positive odd d, and are strictly inside the endpoints for d>1. Thus both quotients satisfy
    log2 Q_B, log2 Q_C > s-t-log2 5 >= 2s/3-3.         (6)
In particular this covers s=q prime: t=1, Q_B=B_s,Q_C=C_s/5. It also covers large prime powers and arbitrary composite s, even if phi(s)/s is small.

Suppose the following numerical conditions hold for K, defined using s and M only:
    s>=1024 A^2 K,       o_*(M,K)>=96 A K,
    A=4^(K-1),           2^(K-1)<M.                  (7)
The first condition implies 36K<=s and s>=36. Both terms of (4) are <=s/8 by (7), so the low-residual roots in the UNION of the two layers have log mass <=s/4. By (6), the high-residual roots in EACH layer must have log mass
    >2s/3-3-s/4 >= s/3.
Together with (5), using K<=s, this proves
    **D_hi > sqrt(sK)/27 in EACH of the two layers.**  (8)
In particular each side has an actual root with L_p>K. These results use no upper bound on the root count, the opposite-base charge, or any structural parameter.

Translate (8) to a dyadic residual statement. Let R_hi=sum R_p and W_hi=sum W_p in a high-residual layer. Every nonsingleton marked tree contributes at least one to R_p. Every singleton binary root has h_p=1 and p=2*5^w-1>5, hence w>=1 and contributes at least one to W_p. Therefore the number of high-residual roots is <=R_hi+W_hi, and
    D_hi <= 2 R_hi+4 W_hi.
Consequently
    **2 R_hi+4 W_hi > sqrt(sK)/27**                   (9)
in each side, even if marks maximize h across the whole tree. Here all residual quantities are actual costs, not chosen upper bounds.

An explicit always-available K for large M: write b=log2 M. For b>=2^16 set K=floor((log2 b)/4). Then A<=sqrt(b)/4, o_*>b/2 by (3), and K>=4. Also 36K<=s and 2^(K-1)<M. The right side of (4) is at most
    sqrt(b*s*K)+6sK/sqrt(b).
Indeed use the two estimates on A and o_*. Since b>=65536, 48K<=12 log2 b<=sqrt(b); the last inequality holds at b=65536 and sqrt(b)/log2 b increases thereafter. Also 8 sqrt(bK)<=8b<=2^(b/2)<=sqrt(s) (the middle comparison holds for b>=16 and is increasing in relative ratio). Therefore both terms are <=s/8. This gives (8),(9) with this K, without the need to check (7) separately. The deliberately large cutoff M>=2^(65536) is explicit, not a claim that realistic smaller orders are too small; (4) and (7) can give much smaller effective thresholds using the actual orders.

Choose M the largest prime-power factor of s. In ANY escaping sequence s->infinity, M->infinity, since bounded M would imply s divides the lcm of all positive integers up to a fixed M. Hence the derived K->infinity (indeed at least of order log log log s, since log2 s <= M log2 M). We have now proved an unconditional dispersion property in BOTH signed halves, even when the number of marked vertices is as large as the number of roots. In the specific prime-s case M=s, K is of order log log s. In the bounded-transfer branch X<=X0, equation (9) and W_hi<=X-1 imply R_hi>sqrt(sK)/54-2(X-1), so an unbounded amount of actual dyadic mass must lie outside the largest height of each component, separately on both sides. This does not assert a bound on X or exclude the remaining diffuse mass.

For reference, (7) in the prime-s case reduces to a direct condition on s and ord_s(2); for K=1,2,3,4 the sufficient pairs (minimum s, minimum order) are respectively (1024,96), (32768,768), (786432,4608), (16777216,24576). They imply the existence of high-residual roots, not the existence or exclusion of H2 solutions with those exponents.

## 5. A second mass estimate using prime leaf heights (stronger in the bounded-X branch)

This estimate uses a different choice of mark: choose one actual leaf in each root tree, for instance the leaf of largest dyadic height. It is NOT asserted for arbitrary internal marks. For a low-residual root the leaf height is <=3 sqrt(sK) by (2) when 36K<=s. If the marked leaf is pure, its label is 2^h-1, hence h is prime by factorization of 2^h-1 when h is composite; distinct pure marked leaves have distinct h. Mixed marked leaves are at most the actual total charge W of the considered collection of trees. Thus we may count the low-residual roots by pi(4 sqrt(sK))+W. This count does not assume a number of leaves or root trees.

For completeness the elementary bound pi(x)<=9x/log2 x for x>=16 follows by bounding primes in (n,2n] via the central binomial coefficient: their product divides binom(2n,n)<=2^(2n). Summing dyadic intervals gives theta_2(x)=sum_(p<=x)log2 p<4x. Split primes at sqrt(x) to get pi(x)<=sqrt(x)+8x/log2 x<=9x/log2 x. This is an elementary estimate, not an external analytic input.

For s>=41, 1<=K<=s/36, equation (2) yields
    **sum_(L_p<=K) log2 p <= 288 sK/log2 s + 4W sqrt(sK)**.   (10)
Here use x=4 sqrt(sK)>=16, log2 x>=(log2 s)/2, and the prime count. This holds for either full signed half separately, or any collection of distinct binary-root trees, with W its own five-charge.

Take the full ordinary root set of either signed half, and define from the ACTUAL W
    K=floor min{(log2 s)/2304, s/[1024(W+1)^2]}.
If K>=1, then 36K<=s, and both terms in (10) are <=s/8. The ordinary root product in either full half exceeds 2^(s-4), since B_s>=2^(s-1), C_s/5>=2^(s-1)/5. Hence the high-residual root mass exceeds s-4-s/4>=s/2. From (5) it follows that
    **2 R_hi+4 W_hi > sqrt(sK)/18**                    (11)
for these leaf marks. In a bounded-X sequence, W<=X-1 is bounded and K=floor((log2 s)/2304) eventually, giving an explicit square-root-log lower bound on the actual residual outside one selected leaf per tree, independently on the two sides. This leaf-mark result is distinct from (9); it does not give the stronger log-scale statement for arbitrary internal marks. In particular it is not claimed that all large heights are leaves.

## 6. Reproduction, limitations, and next target

Executed audit.mjs twice in the JavaScript runtime; outputs agreed. Saved actual verification.json. Counts: 400 synthetic trees and 3230 arbitrary-vertex affine representations, 107184 divisibility inputs with 1070 actual divisibility hits and nearest-multiple checks, 5585 congruence coefficient pairs with 20121 matching exponents (3919 with nonunit coefficients), 12 coefficient count bounds, 606 signed quotient identities/mass comparisons, 30 small exact source factorization rows/42 root modulus checks, 572 exact threshold endpoints, 174 root-mass counting controls, 99985 prime-count controls. These are overlapping finite arithmetic tests, not proof by testing or an enumeration of actual H2 solutions. Synthetic labels need not be prime and small sources need not satisfy E. The central coefficient, modular, divisibility, counting and threshold inequalities use integer arithmetic. A supplemental square-root comparison and finite prime-count regression use Math.sqrt/log2 only on small inputs; all universal real inequalities are proved in Sections 2--5. Reproduce node audit.mjs. Exact readback blobs: audit.mjs 367dd172c249580d9ab25cf43bd43f2f4990aff7, verification.json a02cdcf78f916da81f57c0d8ffaf7efb63e167b6. Local command-v lean/lake returned no executable. No fresh Lean kernel or axiom audit, no official submission, role change or old-repository write.

The new theorem gives a uniform low-residual log-mass bound (4), unconditional high-residual obligations (8),(9) with a derived K(M), and the stronger leaf-mark estimate (10),(11). No assumption of bounded root count, leaves, individual coefficients of unrestricted trees, or transfer is used for (4)--(9). These are necessary conditions, not absolute a/e/X bounds. They do not rule out actual solutions whose root trees have increasingly diffuse dyadic or five-adic residual charges. In particular the large single-prime s case is not closed. The next obligation is to use actual exact source factorization or cross-source unique supply to contradict this required dispersion, rather than assume an upper bound on residual costs. Original H2 and Erdős #1052 remain OPEN. The even-e branch is not treated here.
