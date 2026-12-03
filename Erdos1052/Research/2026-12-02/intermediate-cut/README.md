# Erdős 1052 — intermediate-cut gaps and finite smooth exponent families

2026-12-02 JST. M = mathematical proof (with external Matveev theorem); C = exact executed arithmetic certificate; O = open. **Original H2 is not proved.** The new result treats large extension ratios, by cutting at an intermediate divisor, rather than merely improving the prior bound on the final ratio.

Start index retrieved, blob `9f2b67a992aa5ffe9f874c499fa78db58c0702fc`; ledger retrieval returned HTTP 429. Latest concurrent ledger and novelty could not be confirmed. No further GitHub API requests after 429. The locally preserved nested_gap, matched_transfer, packet_limit reports were read; all 8+8+6=22 SHA256SUMS entries checked. Forced-parent and two-leaf proof text consulted; the q-power parts needed below are re-derived explicitly. Pinned original H2 blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`, parent `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`. No assignment, lease, beat/note or official submission change.

## 1. Exact setting

Write an actual H2 solution as n=2^a 5^e prod_{p in P}p, with a,e positive and ordinary primes P distinct and excluding 2,5. The unitary-perfect identity is

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.

At each ordinary prime the supply valuation is exactly one. Hence the complete downward closures D2(a),D5(e) are disjoint forests, with children the ordinary prime factors of p+1; each vertex has exactly one supplier and all children smaller. For S write F(S)=prod(1+1/p), h(p)=v2(p+1), t(p)=v5(p+1). The exact balances are

    (1+2^-a) F(D2(a))=5^X/2^Y,
    (1+5^-e) F(D5(e))=2^(Y+1)/5^X,
    X=v5(2^a+1)+sum_D2 t>0, Y=sum_D5 h=floor(log2(5^X)),
    Y<=a, X<=e.

Assume two actual solutions (a_i,e_i), i=1,2, with a1|a2, e1|e2, both quotients odd. By the elementary factor divisibility x+1 | x^r+1 for odd r, the corresponding complete forests are nested. Let m=min(a1,e1), u=2^-a1, v=5^-e1. Write S2=D2(a2)\D2(a1), S5=D5(e2)\D5(e1). Exact normalized balance gives

    F(S2)F(S5)=(1+u)(1+v)/[(1+2^-a2)(1+5^-e2)]<(1+u)(1+v).

For every intermediate divisor a1|c|a2, c/a1 odd, use D2(c), the actual deterministic closure of 2^c+1 contained in D2(a2). It need not already yield a unitary-perfect number. Put W=X2(c)-X1>=0, H=sum_{D2(c)\D2(a1)} h, where X2(c)=v5(2^c+1)+sum_{D2(c)}t. Cancellation of the complete forests gives

    lambda2=2^(H-(c-a1))5^W
           =[(1+2^-c)/(1+u)] F(D2(c)\D2(a1)).

Likewise for e1|f|e2, f/e1 odd, define V=X5(f)-X1, X5(f)=f-sum_{D5(f)}t, H'=sum_{D5(f)\D5(e1)}h. Then

    lambda5=2^H'5^(-V)
           =[(1+5^-f)/(1+v)] F(D5(f)\D5(e1)).

These are exact equalities by factorization, not an assumption of a matched cut. For f>e1 the quotient (5^f+1)/(5^e1+1) is an odd 5-free integer >1 (v2 of each source is 1), so a new ordinary root exists, H'>=1. Since the correction ratio is <1 and the added product <2, lambda5<2. V<=0 would imply lambda5>=2. Therefore 1<=V<=f-e1; the upper bound follows from nonnegative new t. In particular e2>e1 implies X2>X1 and a2>a1. The latter follows because a fixed binary source uniquely determines its charge.

Both lambda values lie strictly between 1/2 and 2: lower bound 1/(1+u) or 1/(1+v); upper bound (1+2^-c)(1+v) or (1+5^-f)(1+u), each <=(3/2)*(6/5)<2. They satisfy

    |lambda_i-1| < 3*2^-m.                                            (A)

Indeed u,v<=2^-m, lower deviation is less than u or v, and upper deviation is at most u+v+uv<3*2^-m. On the binary side, H>=0 and lambda2<2 imply 5^W<2^(c-a1+1), so W<=c when W>0. On the five side V<=f-e1<=f. No upper bound on a2,e2,transfer or vertex count is assumed.

## 2. A uniform small-charge separation theorem (M/C)

For integer m>=28, integer 1<=w<=m^3, and any integer z, if lambda=2^z 5^(+w or -w) is in (1/2,2), then

    |lambda-1| >= 3*2^-m.                                            (B)

Suppose otherwise. Unique factorization gives lambda!=1. From the interval and 2<alpha=log2(5)<3, the nonzero exponent z has |z|<=3w. Apply the real multiplicative Matveev theorem as stated in Altassan & Luca, JNT, Theorem 2.1, DOI 10.1016/j.jnt.2020.05.005: t=2, field Q, heights <=2,1, B=3w. The constant 1.4*30^5*2^4.5*2 is <(336/5)*30^5<2^31. Hence

    exp[-2^31(1+ln(3w))] < |lambda-1| < 3*2^-m.

Using w<=m^3, ln2>1/2, ln3<2, ln t<=log2 t for t>=1 gives

    m < 4+2^32*(3+3log2 m).

If m>=2^40, let t=m/2^40>=1. Since log2 t<=2(t-1), dividing by 2^32 gives a contradiction: 256t >124+6(t-1)>4/2^32+3+3log2 m. Thus m<2^40, safely take U=2^40.

For any current cap m<=U, let N=U^3. For an exact rational log interval LO<alpha<HI and coprime integers p,q with q>N, set E=max(|q LO-p|,|q HI-p|). If NE<1, then for every 1<=w<=N and integer y, |wp-qy|>=1, hence |w alpha-y| >=(1-NE)/q. The mean-value theorem for exp on the segment between 0 and ln(lambda) gives |lambda-1| >= |ln(lambda)|/2 > |w alpha-y|/4 (choose y to reflect either sign of the exponent of 5). Therefore (A) implies

    (1-NE)/(12q)<2^-m.

The exact certificate generator produces these two reductions (no scanning m or w):

    U=1099511627776, p=11710705613045115666653415578531030195,
    q=5043526386037034724467089982846375347 -> U=125;
    U=125, p=31243955, q=13456039 -> U=27.

It obtains rational log bounds by the atanh series at z=1/3,2/3 with a geometric tail. The independent checker uses ln(5)=2ln(2)+ln(5/4), at z=1/3,1/9 and a separate looser tail. It verifies q>N, gcd=1, NE<1 and (1-NE)*2^(U_new+1)>=12q exactly at both steps. Thus every violation of (B) has m<=27, contradiction. These two certificates plus the analytic bound cover all m, not just an experimental range.

Combining (A) and (B): if m>=28, every intermediate binary cut with c<=m^3 has W=0, and every proper intermediate five cut f<=m^3 is impossible. For binary W=0, lambda2=2^z in (1/2,2) forces lambda2=1. Thus (c,e1) with its two retained complete forests is an actual unitary-perfect solution, keeping X unchanged. It also meets original H2: c divides a2 with odd quotient, retains dyadic valuation and odd 5/7 nondivisibility. If c is odd, 3 is a binary source root exactly once, all other source primes are 1 mod3 by unique supply, and 5 does not divide 2^c+1. Hence (2^c+1)/3=1 mod3, and the binomial expansion mod9 gives c=1 mod3. So c=1 mod6 as required. e1 is unchanged; all ordinary-squarefree and other original restrictions follow. The existing X>=21 theorem implies a1>=48, so m>=28 holds throughout original H2; our new lemma itself only needs m>=28.

## 3. Recheck the earlier same-transfer pair rigidity (M, not counted as new)

Two distinct original H2 solutions with equal X and a2/a1 odd >1 must satisfy a2=a1*q with a1=b*q^j, j>=1, q an odd prime. We give an independent short derivation of the q-power portion used here. The common binary forest is deterministic; the new forest is pure (zero charge) and has F=(1+2^-a1)/(1+2^-a2)<1+2^-a1. For each increased odd prime q, write q^j||u1 (j=0 if absent), a1=b*u1. Its first new prime-power packet Q=(2^(Mq)+1)/(2^M+1), M=b*q^j|a1, is pure and has F_q=(1+y)/(1+y^q), y=2^-M. This follows because the dyadic normalization is in (1,2), as is F_q. If M<a1, a1>=3M and (1+y)>(1+y^3)^2 for 0<y<=1/2, implying F_q>1+2^-a1, contradiction. Thus M=a1. If u1>1, q is its sole odd prime factor. If u1=1, the H2 filters and a1>=28 imply b=2^k, k>=3.

For the latter case and for consecutive prime-power packets, use the following elementary necessary conditions. All pure packets considered here with M>=3 have F_q<4/3, so contain no 3, all labels 1 mod3 and all h odd. Split a tree into upward paths from distinct leaves by choosing one child at every internal vertex. If parent s>=2p-1, (s+1)/s <= p/(p-1)*(s-1)/s, so a whole path from leaf ell contributes <=(ell+1)/(ell-1). Leaves are distinct primes 2^h-1, h odd and prime.

* Odd M>=3: F_q<1+y forces h>=M+2. The sum of 2/(ell+1) over these possible h is <=2y/3, so F_q<=1/(1-2y/3), contradicted by (1+y)(1-2y/3)>1+y^3 for y<=1/8. Thus no pure added q-power for b=1.
* Even M>=6: h>=M+1. If leaf ell0=2^(M+1)-1 absent then h>=M+3, giving F_q<=1/(1-y/3), impossible because (1+y)(1-y/3)>1+y^3 for y<=1/64. Thus M+1 prime. If its actual parent is not 2ell0-1, its path either ends or continues to a parent at least 8ell0-1 (odd h>=3 in unary, or branching with another child>=7). The path ratio is <=1/(1-5y/8); all other paths give <=1/(1-y/3). But (1+y)(1-5y/8)(1-y/3)-(1+y^3)=y(1-18y-19y^2)/24>0. Thus the parent 2^(M+2)-3 is prime as well. In particular M!=2 mod3, M!=4 mod5, M!=1 mod5, because the first two give composite M+1 and the last makes the forced parent a proper multiple of 11 (M even, M=6 mod10).
* For u1=1, k>=3, M=b=2^k. If k has an odd divisor>1, M+1 composite; otherwise k>=4 power of2, M=6 mod10 and the forced parent divisible by 11. Hence u1=1 impossible for a pure extension.
* For b=2, j>=1, q!=3, any two consecutive M=2q^j,2q^(j+1) have at least one M=2 mod3, contradiction. For q=3 two successive new packets would imply 27|u2. But 2^54+1|2^a2+1 then, and 13,279073 are distinct source primes, 279073+1=2*139537 with 139537 prime. Both 13+1 and 139537+1 supply ordinary prime7, impossible. All four primality and divisibility claims checked by trial division and independent sieve.
* For b>=8, k=v2(b), for q-power index i, M=bq^(i-1). If k odd and q!=3, M=2 mod3 on odd i. If k odd and q=3, M in {1,4} mod5 on even i. If k even and q!=5, M in {1,4} mod5 on odd i. If k even and q=5, M=2 mod3 on even i. Thus at least every second packet cannot be pure. The excluded dyadic b=4 is not an H2 case.

Consequently no two consecutive new q-power packets can be pure. The equal-X pair result follows and in particular there is no three-member strict odd-divisibility chain at fixed X. This is a recheck of prior work, not a separate newly counted advance.

## 4. Main new theorem: every nested extension introduces a huge new prime on its smaller side (M)

Take the nested actual pair from Section 1 with e2>e1 and m>=28. If e1<=a1, then for every prime r|e2/e1 with r<=e1^2, f=e1*r is a proper intermediate five cut <=m^3, impossible. Therefore

    P^-(e2/e1)>e1^2                       (e1<=a1).

In particular every prime of the ratio is new in the support of e1, no matter how large the full ratio.

If a1<=e1, each odd prime q|a2/a1 with q<=a1^2 gives intermediate c=a1*q<=m^3. Section 2 constructs actual same-X solution (c,e1). The prior rigidity, re-derived above, forces a1=b*q^j, j>=1, hence q|a1 and q<=a1. Two small prime factors (including repetitions) would therefore be equal to q; c=a1*q^2<=m^3 would be another same-X solution, forbidden by Section 3. So the ratio has at most one prime factor <=a1^2 counted with multiplicity; if present, it already divides a1. If all its factors were small, the ratio would be just this prime and c=a2, implying X2=X1, incompatible with e2>e1. Hence

    exists prime q|a2/a1 with q>a1^2      (a1<=e1).

That prime is new in the support of a1. These statements concern prime factors of the multipliers, not just their final sizes. They hold with no bound on X, no leaf/topology assumption, and no bound on the full extension ratios. At a1=e1 both implications hold. In any infinite simultaneous odd-divisibility chain with a and e tending to infinity, the sum omega(a)+omega(e) must increase by at least one at every strict-e step once m>=28. If e stabilizes, the fixed-X rigidity forbids an infinite chain. Thus no infinite chain can have bounded total distinct-prime count even when successive multipliers are arbitrarily large.

## 5. Finite smooth exponent families without transfer bounds (M)

Fix integer K>=0 and any finite set S of odd primes. Consider all actual original H2 solutions for which v2(a)<=K and every odd prime dividing either a or e lies in S. We prove a uniform finite upper bound on a exists; it is not claimed effective from this proof. No restriction on the multiplicities of primes in S, X, e, forest depth, leaves, vertices or root sizes is assumed.

If a were unbounded, choose a_i->infinity. Since 8 does not divide e, pass to a subsequence with both dyadic valuations fixed. Express the remaining parts by the 2|S| nonnegative exponent coordinates. Each coordinate admits an infinite subsequence which is nondecreasing: either some bounded value occurs infinitely often, or there are arbitrarily large values in each tail and one extracts increasing ones. Iterate this finite number of times, yielding simultaneous odd-divisibility. This is the elementary proof of the needed Dickson lemma. With a_i strictly increasing (subsequence), either e stabilizes or there is a further subsequence with e strictly increasing. In the first case the deterministic five closure fixes X and Section 3 contradicts a chain of length 3. In the second, m_i->infinity, Section 4 requires a new odd prime on at least one side at each step, impossible in fixed S. Thus the stated family is bounded. This is an entire parameter family, not a finite exponent cutoff. It does not rely on fixed-X or fixed leaf counts.

Unconditional consequence about all actual divergent sequences: max(v2(a_i),P^+(a_i),P^+(e_i))->infinity (with P^+(1)=1), since every fixed cap on these three quantities puts the sequence in the proved bounded family. This rules out divergence by merely increasing the multiplicities of finitely many fixed odd primes and keeping dyadic part bounded. It does not rule out dyadic exponent divergence or an escaping largest odd prime.

Exhaustive residual audit: any a_i->infinity sequence has a subsequence with X fixed or X->infinity. Fixed X gives fixed Y and |D5|<=Y; if e_i->infinity a diagonal subsequence of the at most Y ordered primes gives a finite limiting F(D5) with denominator coprime to5, while the exact limit is 2^(Y+1)/5^X, contradiction. Hence e bounded and one can fix e; now the bounded-v2(a), bounded-prime-support class is excluded by Section 5. If X->infinity, e->infinity and Section 5 likewise excludes bounded-v2(a), bounded prime supports on both sides. The residual in each regime is unbounded v2(a) or an unbounded largest odd prime on a side. Simultaneously nested residual chains need endlessly many new primes; incomparable residuals are not eliminated. These cases cover all hypothetical divergences, not a proof they are all impossible. The two-source model/irrationality obstacles from earlier reports remain.

## 6. Verification and sources

`bash RUN.sh` (Python 3.10+, standard library) replays the exact two determinant steps 2^40 ->125 ->27, 128 pure-ratio arithmetic controls, four exact prime witnesses, 160 residue controls and 336 near-unity controls. Independent verifier checks the determinant witnesses using different rational log bounds, the universal coefficient inequalities and all residue classes, and an independent sieve up to279073. The finite checks supplement the paper proofs and external Matveev theorem; they do not prove H2 by extrapolation. Lean/lake absent, new K=0, axiom audit not run.

Sources: original pinned H2 https://github.com/lefttosolve2/open-math-agents/blob/a281424dd2b3c2298ce896065a48a01f50f853e5/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean ; Matveev theorem as stated in Altassan & Luca Theorem 2.1 https://doi.org/10.1016/j.jnt.2020.05.005 ; earlier X>=21 report https://github.com/miracleyacchi-lab/open-math-agents/blob/research/erdos1052-shared-ledger/diagnostics/erdos1052-research/reports/transfer20_b4_20261202/README.md ; earlier nested_gap, packet_limit, matched_transfer local reports. Original problem listed open at https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052 . A newly public preprint on nearly squarefree odd parts (Hargrave, Zenodo 24713536, 2026-12-01) was located via a news report; its square/cube and other low multiplicity results are not applicable to the present e>=41 branch; no unverified claims from that preprint used. New result not asserted historically novel beyond consulted records. Unconditional H2 still O. API 429 blocked latest ledger read and publication; pending marker-based appends provided. No official submission change.
