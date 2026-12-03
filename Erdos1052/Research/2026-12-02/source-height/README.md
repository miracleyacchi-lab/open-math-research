# Erdős 1052 — direct source height bounds and high-dyadic root obstruction

2026-12-02 JST. M = paper proof; C = exact computational checks; P = uncompiled Lean candidate; O = original H2 open. The original H2, assignment and official submission branches are unchanged.

Start index blob b4ffef7f584016d32190b35946d7062ba1c24249, ledger 9eec1d08a220fd25302fffa4bcc247f48625168e, previous two-level-cap report c9ccaa3c6479ce9e84bf15d43a0eee76afc3e664. Parent snapshot a281424dd2b3c2298ce896065a48a01f50f853e5, parent Lean blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8, integrated target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Existing K04 (v5 binary source <=2), K05/K06 (exact unique supply), K13 (a>=14 in H2) are inputs; prior K counts not incremented. No new lower-bound campaign.

## M1. Direct binary-source inequality, no bounds on e,X or total vertices

Assume original H2 and exact positive balance (E). Write

    2^a+1 = 5^w prod_i p_i,   0<=w<=2,
    p_i+1 = 2^{h_i}5^{t_i}d_i = c_i 5^{t_i},
    D = prod_i d_i, C = prod_i c_i, r = number of ordinary binary roots.

The d_i are odd, coprime to 5, and mutually coprime by unique supply; they are exactly products of the direct ordinary children. Root 3 is included if present. r=0 implies a=2 from w<=2, so treat r>=1. For every binary root h_i<=2: if h_i>=3, p_i=7 mod8, hence 2 is a quadratic residue and its order divides the odd integer (p_i-1)/2, contradicting 2^a=-1 mod p_i. If a is even, v2(ord_p(2))=v2(a)+1>=2 implies p=1 mod4, so h_i=1.

Reorder t_1<=...<=t_r. For 0<=j<r put

    K_j = prod_(i<=j) p_i * prod_(i>j) c_i,
    T_j = w + sum_(i>j) t_i,
    P_j = prod_(i>j) (1 - 1/(c_i*5^t_i)).

Exact identity: K_j 5^T_j P_j=2^a+1. Every p_i>=3 gives P_j>=(3/4)^r. Also 5^(w+sum t_i)<=2^a+1<5^a for a>=1, so T_j<=a and 2^-a<=5^-t_(j+1). Therefore

    0 < Lambda_j = K_j 5^T_j 2^-a - 1
      = (1-P_j+2^-a)/P_j
      <= 2^r(r+1) 5^-t_(j+1).

Use the real rational case of Matveev's theorem, at most 3 logarithms, D_field=1, exponent bound B=a. K_j>=2 and h(K_j)=log K_j; the other heights are log 2 and log 5. Drop any zero-exponent term. The safe constant 2^40 is greater than 1.4*30^6*3^4.5*log(2)*log(5). Thus log Lambda_j > -2^40(1+log a) log K_j. Source: Altassan and Luca, JNT, DOI 10.1016/j.jnt.2020.05.005, Theorem 2.1. This is external paper input, not a new Lean theorem.

Set S_j=1+log C+log(5) sum_(i<=j)t_i. Then log K_j<S_j, and r log2+log(r+1)<=2r log2<=2 S_j. With ell=bitlength(a) and K=2^42(1+ell), comparison gives S_(j+1)<K S_j. Finally a log2<log(2^a+1)<=w log5+log C+log(5)sum_i t_i<5S_r. Since log2>1/2 and log C<=2r+log D,

    a < 10(1+2r+log D)[2^42(1+bitlength(a))]^r.   (A)

The form is always positive; no degenerate signed expansion or S-unit block assumption. This uses only root and immediate-child data, rather than the earlier Matveev bound by all vertices N2. No cap on X,e,t_i,L,K,depth.

For fixed integer R>=1, real C0>=0 and 0<=theta<1, if r<=R and log D<=C0*a^theta then a is uniformly bounded. Explicit example of a computable bound: set delta=1-theta, M=10(1+2R+ceil(C0))*2^(42R), E=ceil(max(16,(4R/delta)^2,2(1+bitlength(M))/delta)). Then a<2^E: with x=log2 a>=E, log2(2+x)<=2 sqrt(x) and the logarithm of M(2+x)^R is strictly less than delta*x. E.g. R=2,C0=1,theta=1/2 gives E=364. This is an upper on a, not merely a bound on the number of solutions.

## M2. Remove the root-count cap when 4 divides a and the child product is sublinear

If 4|a, every binary root has h=1 and must have at least one ordinary child. Otherwise p=2*5^t-1 with t>=1. By quadratic reciprocity, (5/p)=(p/5)=1, since p=-1 mod5. LTE gives v2(p-1)=3+v2(t). Thus v2(ord_p(5))<=2+v2(t). The identity 2=5^(-t) mod p implies v2(ord_p(2))<=2. But p|2^a+1 implies v2(ord_p(2))=v2(a)+1>=3, contradiction. This argument includes every possible t, not a finite search. Distinct roots have distinct ordinary children, so D>=(r+1)!.

For every fixed 0<=theta<1, the branch 4|a, D<=a^theta has a uniform upper bound with no separate r bound. Proof: put x=log a. log D<=theta*x and log((r+1)!)>=r(log r-1) imply limsup r*log x/x<=theta along any a->infinity sequence (bounded r is immediate, and r>=(theta+eps)x/log x forces log r>=log x-log log x+log(theta+eps)). Taking logs in (A) yields x<=O(log x)+r(log x+O(1))<x eventually. No divergent sequence exists under this condition.

For an explicit safe real threshold, delta=1-theta, L=log x. If L>=(16/delta)^2, the factorial estimate forces r<(1-delta/2)x/L: use log L+2<=2sqrt(L), so (log L+2)/L<=delta/8. Meanwhile log K<L+32 and 32/L<=delta/8. The prefactor logarithm log(10(1+2r+log D))<=L+4<=delta*x/8 (using x=e^L>=L^2/2). Hence log RHS(A)<(1-delta/4)x, contradiction. Thus a<exp(exp(256/(1-theta)^2)). The bound is huge but genuinely finite. D<=a^theta is NOT established for all H2 solutions. This does not prove uniform a or uniform D.

## M3. Elementary five-source companion

Write 5^e+1=2 prod_i p_i, r5>=1, p_i+1=c_i*5^t_i with c_i=2^h_i d_i. Sort t_i increasingly. Let K_j=2 prod_(i<=j)p_i. Since t_i<=e (from 5^t_i<=p_i and p_i<5^e+1),

    5^t_(j+1) divides (-1)^(r5-j) K_j - 1.

The integer on the right is nonzero because K_j is even. Thus 5^t_(j+1)<=K_j+1<=2K_j and K_(j+1)<2c_(j+1)K_j^2. Unroll to obtain

    e log5 < 2^r5 (log2 + sum_i log(2c_i)),
    e < 2^r5 (1+r5+sum_i h_i+log D5).

For even e all roots have h_i=1, hence e<2^r5(1+2r5+log D5). With r5<=R, log D5<=C0*e^theta, 0<=theta<1, one has e<[2^R(1+2R+C0)]^(1/(1-theta)). No Matveev input. This is a companion e-bound, not by itself a proof of a bounded. e bounded implies fixed X candidates, but the full fixed-X a-unbounded residual remains open.

## M/C4. All-size parity-branch recheck and a limitation of the relaxed envelope

Independent exact rational computation at B=10000 rechecks the earlier Graham-type upper envelope for parentless 3, no p=2 mod3, and true fixed source component 13->7. Use the complete descendant closures below B and disjoint leaf set packing. For each small component multiply by (B+2)/B to bound its entire high ancestor chain (except true source roots). The large-leaf factors are bounded by 1/(1-S_B), where S_B=sum 2/(2^h5^t) over h>=1,t>=0,h+t odd, 2^h5^t>B+1. Both t-major and h-major geometric summations are computed exactly. U2=1.986946809983988...<R(8,41). This covers unbounded primes, not a finite search in a or e.

For e=2 mod4, the fixed component is forced by 13|5^2+1|5^e+1. Odd a has 3 as a source root and no exceptional prime, so a<=7, contrary to existing a>=14. If 4|a, source 2^a+1 is 2 mod3 and 5-free, so the unique exceptional prime beta=2 mod3 is a binary source root, with 3 its child. The exact H2 exclusions imply v2(a)>=20, hence beta>=2^21+1. Remove beta alone; the residual has parentless 3 and the same fixed source component. F(P)<=U2*(1+1/(2^21+1))<R(8,41), contradiction. Thus in this entire e=2 mod4 branch original H2 requires a=2 mod4. This is a recheck and explicit combination of known envelope and order constraints; do not count it as a wholly new parity theorem or general H2 proof.

For e=4 mod8, the corresponding fixed component is 313->157->79. A concrete finite relaxed no-exception forest with 33 primes, all ordinary child multiplicities one, includes that source component and parentless 3 and has exact product F=472236648286964521369600000000000000000000000/235981201904107097257008520698278659552011651>2. The full list is in verification.json. This rules out obtaining a strict global F<2 by only those relaxed closure constraints. It is NOT an H2 counterexample (indeed its product exceeds 2), nor a proof that imposing exact sources cannot close this branch.

## C/P/O and reproduction

Run `python audit.py > verification.json; python verify_envelope.py`. First program independently trial-divides 40 binary sources (32 meet the source squarefreeness/w filters; 74 stages), 18 five sources (49 stages), tests 1000 synthetic product identities (4506 stages), and exact primality/order tests for 2*5^t-1, 1<=t<=18 (three primes: t=4,6,16). Second program uses SPF and a different subset-packing DP (8192 states in each of two cases) plus h-major tail summation, and obtains both envelopes exactly. Outputs regenerated twice, byte-identical for audit.py. Synthetic and source-only cases are not actual H2 solutions. These tests check integer identities and envelopes, not the universal analytic theorem. SourceHeight.lean is an uncompiled arithmetic candidate; lean/lake absent; new kernel-accepted declarations zero; no axiom audit. No official beat/note/PR/assignment changes.

Next: derive a genuine uniform control on root count and child-product height or contradict the complementary large-height sequences using both exact source equations. No unconditional uniform a bound; no claimed progress percentage. Do not count the previous lower-bound certificates again.
