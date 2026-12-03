# Erdős 1052 — forced Mersenne-leaf intervals without a leaf-count bound

2026-12-03 JST. M = mathematical proof; C = exact finite arithmetic regressions; P = uncompiled Lean candidate; O = open. **The original H2 absolute upper bound on `a` is not proved.** This report extends the pure negative packet argument to arbitrary numbers of leaves and arbitrary branching. It gives new structural exclusions and a stronger upper estimate on the exponent of 3 in the odd part of `a`. Neither bound on total transfer nor the unproved uniform bound on `L+S` is supplied.

## Provenance

No GitHub communication in this run (current research workflow). The historical pinned H2 target blob is `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`, upstream parent blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`. Latest ledger/index not read; no claim of novelty against concurrent work. Read locally preserved rootward_cut, explicit_run_cap, switch_rank, charged_core, matched_transfer, packet_limit, forced_parent, and two_leaf_carry reports. The nine entries of rootward_cut SHA256SUMS passed and its RUN.sh reproduced both saved outputs. Its mathematical results are not recounted. The older forced_parent proof gives the first edge for pure negative packets; two_leaf_carry Section 7 forces a second leaf in the interval below under a two-leaf bound. Here the proof of the second-leaf interval does not use that bound, and the all-leaf three-parent argument gives a new mod-5 restriction when 3 divides M. No claim of literature-wide originality. The public problem is listed open at https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052 . No official submission, assignment, lease or note change.

## 1. Exact setting and normalized pure packet

Use an actual original H2 solution, with positive integers a,e, e>=41, 8 not dividing e, and all ordinary primes (primes other than 2,5) distinct:

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1) 5^e prod_P p.

At each ordinary prime there is exactly one supplier. The binary and five-source complete forests are disjoint; children of p are all ordinary prime factors of p+1, with no repetition. Write p+1=2^h 5^t prod(children), h>=1, t>=0. Write a=b*u, b=2^v2(a), u odd. For each d|u let Q_d=Phi_(2bd)(2), H_d=sum h in its ordinary closure and W_d=v5(Q_d)+sum t in that closure. Packet forests are disjoint and

    F_d=prod_(p in packet)(1+1/p),
    Q_d F_d=2^H_d 5^W_d,   sum_d W_d=X.

A packet is pure if W_d=0, not merely if all its leaves have t=0. For a nonbase negative packet, let r=rad(d), c=d/r, M=b*c, y=2^-M, mu(r)=-1. Assume M even and M>=6. Mobius inversion gives

    R=Q_d/2^(b*phi(d))=prod_(j|r)(1+y^j)^mu(r/j).

All j are odd; the j=1 factor is (1+y)^(-1). The sum of the increments of all remaining factors is at most S0=y^3/(1-y^2). Using product(1-z_i)>=1-sum z_i and 1+z<=1/(1-z),

    (1-S0)/(1+y) <= R <= 1/((1+y)*(1-S0)).          (1)

Since 0<y<=1/64, 1/2<R<1. The latter strict inequality follows from (1+y)(1-S0)>1. For a pure packet, Q_d>1 is odd and coprime to 5, so the ordinary closure is nonempty and 1<F_d<2. The exact power-of-two ratio forces H_d=b*phi(d) and F_d=1/R. Consequently

    (1+y)*(1-S0) <= F_d <= (1+y)/(1-S0) < 1+2y < 4/3.   (2)

Thus 3 does not occur in this packet; all ordinary primes in it are 1 mod3, since a prime 2 mod3 would supply 3 as child. All multipliers are pure powers of 2 and all h are odd (reduce p+1 modulo3). Leaves have distinct labels 2^h-1, with h odd >=3. Each individual leaf contributes at most F_d, so (2) forbids h<=M-1. Therefore each leaf exponent is odd and at least M+1. All of this holds for arbitrary numbers of roots, leaves, vertices and branches.

For a positive packet mu(r)=1 and M>=6, the same bounds with the j=1 factor inverted give 1<R<64/63. If W=0 then H_d-b*phi(d)=1, F_d=2/R>63/32. The five source contains a base component from e mod8: {3}, {13,7}, or {313,157,79}, with product respectively 4/3, 16/13, 320/313. Thus F(D2)<313/160<63/32, contradiction. This earlier positive-packet exclusion is reproduced for completeness, not counted as a new result. The inequality R<64/63 follows by bounding (1+y)/(1-S0) at y=1/64, since both y and S0 increase in y.

## 2. Arbitrary-length consecutive-parent obstruction (M)

Partition the finite forest into paths starting from distinct leaves, by choosing one child at each nonleaf. Every upward edge p to q has q>=2p-1. Hence

    (q+1)/q <= [p/(p-1)]*[(q-1)/q].

Telescoping proves that the entire product of a path starting at a leaf ell is <=(ell+1)/(ell-1)=1/(1-2^(1-h)), where ell=2^h-1. The same upper bound applies to a continuation starting at any ordinary vertex.

If the leaf ell_0=2^(M+1)-1 were absent, the product over all leaf paths would be <=1/(1-y/3), using all odd possible h>=M+3. This is less than the lower bound in (2). Indeed (1+y)(1-y/3)>=1+(2/3)y-y^2/3 and (1+y)S0<2y^3; for y<=1/64 the difference is positive. Thus ell_0 is present.

For i>=0 define the candidate consecutive-parent labels

    p_i=1+2^i*(ell_0-1)=2^(M+1+i)-(2^(i+1)-1).

The first candidate p_0 is a genuine leaf. Suppose the first missing multiplier-2 edge occurs at j>=1: p_0,...,p_(j-1) are genuine consecutive vertices, but their path does not continue through p_j=2*p_(j-1)-1. The forced chain may end at a root. Otherwise the next label q on its assigned path is >=8*p_(j-1)-1, because every h is odd and a different pure unary step has h>=3; a branching step has another ordinary child >=7. If a branch is not assigned to this path, the path simply ends. If the actual parent were p_j, it would necessarily have exactly one child and multiplier2, so it could not be missed by the path partition.

Let p=p_(j-1). The exact product through p is 2^(M+j)/p. If the path continues, its tail is bounded by (q+1)/(q-1)<=8p/(8p-2); if it ends, this remains a valid bound. Thus its entire path product is at most

    2^(M+j)/(p-1/4) = 1/(1-alpha_j*y),
    alpha_j=1-(3/4)*2^-j.                           (3)

For a missing edge j<=i, replace alpha_j by alpha_i (monotone). Suppose no other leaf exponent is at most M+C, where C>=1 is odd. All other leaves start at h>=M+C+2, so their whole-path product is at most 1/(1-beta_C*y), beta_C=(2/3)*2^-C. The product bound uses prod(1-z_i)>=1-sum z_i over distinct exponents; no cutoff on the count or actual sizes of the leaves is used.

Put gamma=1-alpha_i-beta_C. If gamma>=2y, the upper product bound contradicts (2), since

    (1+y)*(1-S0)*(1-alpha_i*y)*(1-beta_C*y)
      >= (1+y)*(1-S0)*(1-(1-gamma)*y)
      > 1+gamma*y-y^2-2*y^3
      >= 1+y^2*(1-2*y)>1.

The strict estimate uses (1+y)S0=y^3/(1-y)<2y^3 and 0<=1-gamma<=1. Consequently, whenever the displayed gamma condition holds, every edge from p_0 through p_i is necessary, under the sole absence of other leaves through offset C. In particular:

* Taking i=C odd, gamma=(1/12)*2^-C. If M>=C+5, all first C consecutive multiplier-2 edges must occur if there are no other leaf exponents at offsets 3,5,...,C.
* Taking i even>=2, C=i+1, gamma=(5/12)*2^-i. If M>=i+3, all first i such edges must occur under absence of other leaves through C.
* Taking i=C=1, gamma=1/24>=2y for M>=6. The first parent p_1 is always forced. This is the old forced-parent conclusion, rederived here for the more general setting M even>=6.

These statements do not assume that any of the candidate labels is prime. If a forced label is composite, that is a contradiction to purity of the actual packet. They do not assert that the path has no branching after the forced portion.

## 3. Main new interval theorem, arbitrary leaf count (M)

Let b>=2 be a power of two and d nonsquarefree; then M=b*c>=3b with c odd. In a pure negative packet, take i=2b-2 and C=2b-1. If there were no other leaf with exponent M+j for odd 3<=j<=2b-1, Section 2's even case would force p_i to be a prime. Its formula is

    p_i=1+2^(2b-1)*(2^M-1)
       =2^(2b-1)*(2^M+1)+(1-2^(2b)).

Since M/b is odd, both terms of the last expression are divisible by 2^b+1. Also p_i>=ell_0=2^(M+1)-1>2^b+1. Thus p_i is composite, contradiction. The whole integer 2^b+1 is a nontrivial divisor; no primality assumption on the Fermat-type base is necessary, and no factorization of it is needed.

**Theorem:** Every such pure negative nonsquarefree packet has a leaf of exponent M+1 and a distinct leaf of exponent M+j for some odd j in [3,2b-1]. This extends the old high-dyadic two-leaf result by removing its restriction on the number of leaves. For b=2, it recovers the old necessary M+3 leaf. For b>=4, the interval is new in the local record without a leaf-count bound. We do not claim that every prime exponent in the interval yields a Mersenne prime.

If 2^h-1 is prime, h is prime (factor 2^(fg)-1 when h=fg, f,g>1). Hence M+1 and at least one of M+3,M+5,...,M+2b-1 must be prime. In fact their Mersenne values must be prime. This necessary condition holds uniformly for all sizes M and all forest shapes, not merely checked exponents.

### An infinite structural class excluded from purity

Define Pi_b=prod_{ell odd prime<=2b-1} ell. If Pi_b divides M, then for each odd j with 3<=j<=2b-1 a prime divisor ell of j divides M+j, and M+j>ell. Thus all the required secondary leaf exponents are composite. Negative purity is impossible. Positive purity is already impossible for M>=6 by Section 1. Hence for every original solution and such d,

    Pi_b | d/rad(d)  ==>  W_d>=1.                    (4)

(For b>=2 the primorial is nonempty and the premise implies d nonsquarefree.) This closes the W=0 case over the entire infinite divisibility class, independent of a cutoff on the exponent or tree complexity. It does NOT show that the H2 solution itself cannot have such packets; a positive charge remains possible.

For an upper-count consequence, write m_q=v_q(u), P_b={ell odd prime<=2b-1}. The number of divisors d of u satisfying the premise is exactly

    C_b=prod_(ell in P_b) max(m_ell-1,0)
        *prod_(q|u, q not in P_b) (m_q+1).

Indeed the prime exponents of such d at ell in P_b must lie in [2,m_ell], and all other exponents may be chosen freely. These disjoint packets each consume at least one transfer unit, so C_b<=X. For b>=8 the squarefree packets, proved charged below, are distinct from these packets, giving 2^omega(u)+C_b<=X. This is an unconditional necessary inequality, not a uniform bound on X.

## 4. Three forced edges and an improved exponent bound for 3 (M)

Suppose M divisible by 12. The potential second leaf exponent M+3 is composite, since M+3>3 and divisible by 3. Hence Section 2 with C=i=3, M>=12, forces the three parents

    p_1=2^(M+2)-3, p_2=2^(M+3)-7, p_3=2^(M+4)-15.

Their primality gives additional restrictions. Since M is even, M=1 mod5 would imply M=6 mod10, and then 11 divides p_1 (2^8=3 mod11). M=3 mod5 would imply M=8 mod10, and then 11 divides p_3 (2^2=15 mod11). In each case the label is greater than 11. M=4 mod5 makes the exponent M+1 composite. Therefore every pure negative packet with 12|M satisfies

    M = 0 or 2 mod5.                                (5)

The M=3 mod5 exclusion from p_3 is the extra restriction over the old forced-parent argument. For b>=4 and 3|d/rad(d) with 5 not dividing d/rad(d), it leaves only M=2 mod5. No leaf-count bound was used.

For b=2^k>=8, first recall/rederive that all squarefree packets are charged. The base if pure would give F(D2)>=2/(1+2^-b)>313/160. For any nonbase squarefree d, M=b; positive purity was ruled out above. Negative purity forces ell_0 and p_1 prime. The exponent b+1 prime implies k is a power of two (if k has an odd divisor >1, factor 2^k+1). Since k>=3, k is then a multiple of four, making b=6 mod10 and p_1 divisible by11. Contradiction. This is an earlier result, not new here.

Let r=omega(u), m=v3(u)>=1. For q=3 and j>=2 with 3^j|u, the packet is negative and M=b*3^(j-1) is divisible by 12 and not by 5. If it is pure, (5) forces b*3^(j-1)=2 mod5. The order of 3 modulo5 is 4, so among j in [2,m] at most ceil((m-1)/4) packets can be pure. Equivalently j-1=k-1 mod4, since 3=2^3 mod5. The 2^r squarefree packets (including the base) are charged, and among the distinct additional 3-power packets at least floor(3*(m-1)/4) are charged. Consequently

    X >= 2^r + floor(3*(m-1)/4),
    m <= floor((4*(X-2^r)+6)/3).                    (6)

The prior uniform multiplicity bound for q=3 used at least half the prime-power packets as charged (after the squarefree term). Here at least three quarters of the additional packets are charged asymptotically. If desired one can add the previous separate-prime charge costs for q!=3; they are not needed for (6).

A simultaneous count across all divisors is also possible. For each fixed d0|u/3^m with v5(d0)<=1, consider d=3^j*d0, 2<=j<=m. Each M is divisible by 12, not by 5. If mu(rad(d0))=-1 the packet sign is positive and all are charged; if it is +1 at most ceil((m-1)/4) of them can be pure. Let D0 count such d0, and Dplus count those with mu(rad(d0))=+1 (including d0=1). Then

    X >= 2^r + (m-1)*D0 - ceil((m-1)/4)*Dplus.      (7)

All these packets are nonsquarefree, hence disjoint from the squarefree contribution. The distinct labels of ordinary primes supply the disjointness needed to add charges. Equations (6),(7) are upper restrictions on exponent complexity in terms of X, not proofs of absolute finite complexity.

## 5. Verification and precise scope

`audit.py` uses Fraction and Mobius products; `verify.py` independently evaluates full cyclotomic factors by successive integer division and checks the envelope comparisons by integer cross multiplication. Both derive the base-collision identity in separate ways (modular exponentiation and explicit integer decomposition), check the primorial divisors (trial factor and sieve/gcd), and count the q=3 charge candidates independently (modular loop versus arithmetic residue class). Both executed outputs agree byte-for-byte. Counts are taken from the JSONs, not claimed exhaustive for all exponent values: 120 negative normalizations, 78 mandatory-first-leaf comparisons, 78 first-parent and 78 positive-packet envelope comparisons, 1872 path-product identities, 3003 odd-index forced-run inequalities, 133 even-index collision inequalities and 133 base-collision congruences, 247 primorial-offset divisors, 50 three-parent inequalities, 10 mod-11 obstructions, and 12400 q=3 multiplicity controls. Path arithmetic controls permit composite labels: this checks the envelope identity, not prime existence. Universal conclusions rely on the paper proof in Sections 1–4, not on finite regressions. No new actual H2 solution was found or asserted.

No Lean/lake executable available. `ForcedLeafIntervalArithmetic.lean` is an uncompiled candidate containing two elementary algebra identities; not a formalization of the complete interval theorem, not a complete H2 solution, no new K or axiom audit. No GitHub write/readback; pending ledger and index are included separately. No artificial completion percentage. Next essential problem: control arbitrarily large *charged* packets or rule out the fixed-X multi-path and unbounded-X divergent sequences. The new results do not prove a uniform bound on X, J, largest prime divisor of u, or a. Extending the list of congruences alone does not settle the original problem.
