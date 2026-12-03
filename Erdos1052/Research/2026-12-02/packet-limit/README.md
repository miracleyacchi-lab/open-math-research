# Erdős 1052 — packetwise compactness and odd-divisibility rigidity
2026-12-02 JST. M = mathematical argument; C = executed arithmetic regression; O = open. Original H2 remains unproved. No unconditional absolute bound for a is claimed. This turn prioritizes necessary structure of divergent exact solutions, not larger finite sieves or additional assumed leaf/vertex caps.

## 0. Provenance
Start-of-turn live index retrieval failed HTTP 429. No latest ledger or concurrent-research novelty check was possible, and no further API requests were sent after 429. Last confirmed earlier index blob 9f2b67a992aa5ffe9f874c499fa78db58c0702fc and ledger blob 712acf203d3d0911fb9752bed7880e770dab355e are not asserted current. Original pinned H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 retained. Verified all SHA256SUMS entries of prior local_packet_charge_cap (7), forced_parent_cap (6), unconditional_audit (6), and two_leaf_carry (10) archives; 29 entries total. Existing theorems below are paper inputs from these reports, not recounted as new. No official submission, lease, assignment, beat or note change.

## 1. Exact hypotheses and previously established inputs
Use positive exact balance

    (2^a+1)(5^e+1) product_P(p+1) = 2^(a+1)5^e product_P p,

where P consists of distinct ordinary primes (other than 2,5). At each ordinary prime the valuation is one, so the two source forests D2,D5 are disjoint complete downward closures, and each ordinary prime has a unique supplier. Let F(S)=product_(p in S)(1+1/p), h=v2(p+1), t=v5(p+1), X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h. Then

    (1+2^-a)F(D2)=5^X/2^Y,
    (1+5^-e)F(D5)=2^(Y+1)/5^X,
    2^Y<5^X<2^(Y+1), X<=e.

For a=b*u, b=2^k, u odd, Q_d=Phi_(2bd)(2) for d|u. These multiply to 2^a+1; ordinary source primes, and their complete descendant forests D_d, are disjoint. Write H_d=sum_Dd h, W_d=v5(Q_d)+sum_Dd t. Then sum W_d=X and Q_d F(D_d)=2^H_d 5^W_d. Let R_d=Q_d/2^(b phi(d)), z_d=H_d-b phi(d), so R_d F(D_d)=2^z_d 5^W_d. The H2 filters give k=0,1,20,24 or >=33, in particular no k=2 and no small a<=2. (Only k=0,1 or >=3 and a>2 are needed in the pair argument.)

Use the following prior results, with the scope exactly as in the cited local reports:
* local_packet_charge_cap, Sections 2–3: a uniform cap on W_(q^j) for all odd prime powers dividing u bounds omega(u) and every v_q(u) uniformly, independently of b or the largest prime. In particular fixed X bounds tau(u). Odd-a H2 packets at prime powers are all charged.
* forced_parent_cap, Sections 2–3: for k>=3 every squarefree packet, including base d=1, is charged; for each q, the modular restrictions on pure q-power packets forbid consecutive pure packets (details in Section 4 below).
* two_leaf_carry, Section 3: a negative pure packet with M=2 mod4, M>=6 requires both M+1 and M+3 prime, hence M=1 mod3. This portion of the preceding proof requires no bound on the number of leaves.
* unconditional_audit, Section 1: there is a uniform summable reciprocal tail on all actual finite forests (h,t smooth leaves, upward growth at least q-1>=2(p-1)). In particular products commute with the diagonal pointwise membership limit. Fixed X implies bounded e; at fixed e the five forest, Y and X are determined.

All of these are existing research results, not new Lean acceptances. The first lemma is needed for the finite packet indexing below. The pair theorem in Section 4 does not use the bounded tau conclusion.

## 2. Packetwise subsequence decomposition (new M)
Assume a divergent sequence of exact H2 solutions a_i->infinity with X_i=X fixed. Previous fixed-X finiteness gives a subsequence with e fixed. Because tau(u_i) is bounded by the existing uniform charge theorem (W_(q^j)<=X), pass to a subsequence with a fixed number r of odd prime factors and fixed multiplicities m_1,...,m_r. Order the primes increasingly, and take a further subsequence for each coordinate q_l(i) so it is either constant or tends to infinity. Also b_i is constant or tends to infinity. These steps use finitely many coordinates and no bound on their values. Label all packets by the fixed finite index box j=(j_1,...,j_r), 0<=j_l<=m_l. Its divisor is d_i(j)=product q_l(i)^j_l. This includes d=1.

By Möbius inversion, putting c=d/rad(d), M=b*c and y=2^-M, the exact ratio is

    R_d = product_(s|rad(d)) (1+y^s)^mu(rad(d)/s).

For d=1 take rad(1)=1. All these ratios lie strictly between 1/2 and 2 by the previous elementary product bound. Since W_d is an integer between 0 and X and 1<=F(D_d)<2, the integer z_d is in a fixed finite range depending only on X. After another finite subsequence selection, each W_d and z_d is constant for each packet index. Write these constants W_j,z_j.

The limits of R are explicit:
(A) If b_i tends to infinity, or any growing q_l occurs with j_l>=2, then M_i tends to infinity, and R->1. Indeed sum_(s>=1) y^s=y/(1-y)->0 bounds the total logarithmic error (or use product inequalities). This includes the growing-base packet.
(B) Suppose b is constant and the packet contains t>=1 growing prime coordinates, all with j_l=1. Let d0 be the product of its fixed prime coordinates with their selected exponents. Then c=d0/rad(d0) is constant, and

    R_d -> R_(d0)^((-1)^t).

Proof: among divisors s of rad(d), those involving only fixed primes give exactly that product by multiplicativity of mu on the coprime radical factors. Every other s is at least L_i, the least of the included growing primes. Their factors have total y^s bounded by y^L_i/(1-y)->0, uniformly in the set of such divisors. Thus the multiplicative error tends to 1. The fixed packet d0 is actually present in every solution of the subsequence, including d0=1.
(C) If b,d are both constant, the packet and its finite ordinary descendant forest are constant, because the forest is the exact downward closure of its fixed source factors.

Consequently each packet's F has an explicit rational limit

    L_j = 2^z_j 5^W_j / lim(R_d).

The diagonal selection of memberships in every indexed packet is possible for the countable set of ordinary primes (finitely many packet indices); the uniform tail ensures F(S_j)=L_j on its limiting support S_j. Distinct S_j are disjoint, and each is closed under ordinary factors of p+1, with at most one parent for each vertex. No source attachment at infinity is asserted.

Every variable packet also has all its ordinary source roots tending to infinity. Indeed if p|Q_d and p ordinary, ord_p(2)=2bd. To prove this, its order has two-part 2b because 2^(bd)=-1 mod p, and odd part d'|d. If d'<d then p divides 2^(bd')+1, hence one earlier packet Q_f with f|d'; together with Q_d this repeats p in 2^a+1, forbidden by exact ordinary supply. Thus p>=2bd+1, which tends to infinity for a variable packet. This argument does not require that each fixed vertex of its limiting forest has a finite parent.

## 3. No finite nonempty variable packet limit (new M)
For any finite nonempty downward-closed ordinary prime forest S with unique parent, cancel the ordinary factors of each p+1 against the denominators of F(S). The exact reduced fraction is

    F(S)=2^(sum_S h) 5^(sum_S t) / product_(roots of S) p.

Here a root means a vertex with no parent inside S, not necessarily a source root. A finite nonempty forest has a maximal label, hence at least one root, so the reduced denominator is >1 and is a product of ordinary primes of S. There is no remaining cancellation because these primes are not 2 or 5. This is also true for a finite limiting forest with parents escaping to infinity.

For a variable packet in case (A), L_j has denominator supported on {2,5}. For case (B), its denominator is supported on {2,5} together with the ordinary prime factors of Q_(d0). Every such ordinary prime is in the fixed packet d0 (case C), hence excluded from S_j by disjointness. Therefore in both cases the denominator cannot be the nonempty product of ordinary roots of S_j. Contradiction if S_j finite nonempty. Each variable packet's support is thus empty or infinite, with empty exactly when L_j=1 (all factors exceed 1). This is a new packetwise obstruction, not a proof that every such infinite forest is impossible.

Consequences:
* In (A), if W_j=0 then L_j=2^z_j, and 1<=L_j<=313/160<2 (the earlier fixed five-base product bound under 8 not dividing e). Thus L_j=1 and every vertex escapes. If W_j>0 then L_j=T(W_j)=5^W_j/2^floor(W_j log2 5), so S_j is infinite and has even denominator. In particular if b_i->infinity, all 2^r squarefree packets have positive charge by the preceding forced-parent theorem, hence give disjoint infinite supports. No upper bound on their number is new here; the point is the forced form of each support.
* In (B), if Q_(d0) has an ordinary prime factor, that prime has nonzero valuation in L_j, so L_j cannot be 1 and the support is infinite. For odd t, L_j=2^(z_j-b phi(d0))5^W_j Q_(d0); its 2-exponent is strictly negative because Q_(d0)>1 is odd and L_j<2. For even t, an ordinary prime factor of Q_(d0) remains in its denominator but is absent from its support. These are separate rational targets, not just a rational product over D2.
* If b is fixed and a growing odd prime q_i occurs, its packet d=q_i has d0=1, t=1 and L=2^(z-b)5^W(2^b+1). This is >1, since its odd numerator is >=3 and hence cannot be a power of 2. Thus the q-packet alone must give an infinite prime forest with this explicit rational limit and every root escaping. This conclusion also holds at b=2, Q_1=5. In all cases no extra bound on depth, branching or number of leaves is assumed beyond the analyzed fixed-X branch.

Remaining issue: rational limits of infinite prime forests with one parent at most and finite total mixed charge are not ruled out by this argument. A finite-denominator contradiction cannot be extended to infinite products by simply passing valuations through a real limit. The source roots escaping do not imply that all finite labels lack a parent, nor that every finite limit component comes from a fixed source. No lifting sufficiency is claimed.

## 4. Odd-divisibility rigidity for actual solution pairs (new M)
This theorem uses no fixed bound on any solution parameter. Take two actual H2 solutions with equal transfer X (in particular, this holds if e is equal), and a2/a1 an odd integer >1. Then b is the same and u1|u2. The complete downward closure of every common packet is identical in both solutions. Thus all extra packets in the second have W=0 by nonnegativity and equality of total charge. Moreover their product of ratios is exactly

    G = F(D2_2)/F(D2_1) = (1+2^-a1)/(1+2^-a2) < 1+2^-a1.

Let q be any prime whose exponent in u2 exceeds its exponent m in u1 (m=0 if absent). Its first additional q-power packet has M=b*q^m, a divisor of a1. Since W=0, the exact negative q-power ratio is

    F_q=(1+2^-M)/(1+2^(-Mq)).

Indeed its R=(1+2^(-Mq))/(1+2^-M) lies in (1/2,1), and the integral dyadic normalization forces U=1 from 1<F_q<2. If M<a1, then a1/M is an odd integer >=3. With y=2^-M in (0,1/2],

    1+y > (1+y^3)^2

because 2y^2+y^5<1. Hence

    F_q >= (1+y)/(1+y^3) > 1+y^3 >= 1+2^-a1 > G,

contradicting F_q<=G. Therefore M=a1, so u1=q^m. Since a1>2, u1=1 would imply k>=3 under H2, but every squarefree q-packet is then charged by the preceding forced-parent theorem. Thus u1>1. For every increased prime q the same M=a1 argument applies, so there can be only one increased prime, and u2 is also a power of that q.

Finally there cannot be two consecutive new pure q-power packets:
* k=0: all q-power packets charged in odd-a H2 (prior lemma).
* k=1: every additional q-power has j>=2, M=2q^(j-1)>=6 and M=2 mod4. The previous second forced leaf theorem requires M=1 mod3. If q=3 or q=1 mod3 this is impossible; otherwise q=2 mod3, and only even j can be pure. Thus two consecutive j cannot both be pure.
* k>=3: the previous forced-parent restrictions on pure packets are M!=2 mod3 and M not congruent 1 or4 mod5. For k odd and q!=3, odd j forbidden by mod3; k odd and q=3, even j forbidden by mod5; k even and q!=5, odd j forbidden by mod5; k even and q=5, even j forbidden by mod3. In each case at least every second j is charged.

It follows that necessarily

    u1=q^m, u2=q^(m+1), a2=q*a1, m>=1, k>=1.

In particular at fixed X the strict odd-divisibility order of actual exponents has height at most two (a chain a1<a2<a3 would have a3/a1=q^2 or product of two primes, contradicting the theorem). At fixed e it has the same height, since the exact five-side closure determines X. This excludes all infinite exact odd-multiple chains with fixed transfer, without imposing an exponent-search range. It does not rule out infinite antichains of unrelated exponents, or unbounded X. No assertion that a comparable pair actually exists.

## 5. Executed verification and status
`python audit.py > verification.json` uses the standard library and exact integers/Fractions. Checks: 200 normalized cyclotomic identities by direct divisor recurrence and Mobius product; 80 escaping-radical interval controls; 32 growing-M interval controls; 41 root-order checks in small squarefree ordinary sources; 18,240 modular no-adjacent-pure checks; 512 elementary ratio comparisons; 4,034 small combinatorial pair controls, with 29 relaxed pairs meeting necessary rules (NOT actual solutions). All passed. These are arithmetic regressions, not a numerical proof of an infinite theorem or an independent proof of prior mathematical inputs. RUN.sh repeats the audit and compares byte equality. Lean/lake unavailable, new K=0, axiom audit not run. No new proof of absolute a-bound, no progress percentage or count of all H2 branches closed. The conclusions narrow the fixed-X divergent branch to exact per-packet infinite supports and exclude fixed-X odd-multiple chains, but unbounded X and infinite antichains/multiple-path limits remain open. Current public original problem listing: https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052; neither claims a solution. No new external theorem assumed.
