# Full-order binary root: totient stripping and direct-child lower bounds (2026-12-15 JST)

Paper-level partial theorem, not H2 closure. Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. New point: the direct-child product of a SINGLE selected low-own-charge root in the full-order binary packet is forced to grow, even when the five-adic part of phi(d) grows without bound. Also an all-divisor weighted direct-child budget. No bound on the charge, depth, number of roots, branches or exponent-prime alphabet. The older linear-binary-child-mass-20261207 already proved the stronger global a<M2 for official H2, where M2 is the product of ALL binary true roots' immediate children. We do not claim to improve that global a-bound or to prove M2 bounded.

## 1. Exact setting and inherited input

Assume an actual single-five unitary perfect number satisfies
(2^a+1)(5^e+1)prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
a,e>=1, P a finite set of distinct odd primes outside 5. Each ordinary prime has one supplier of multiplicity one; descending ordinary edges are disjoint complete trees owned by their two source numerators. We treat even a=b*u with b=2^v2(a)>=2 and u odd, without the other H2 filters. Put Q_d=Phi_(2d)(2^b) for d|u. Every ordinary prime p|Q_d has ord_p(2)=2bd, since a proper odd part of the half-order would give an ordinary prime in an earlier cyclotomic packet and violate multiplicity one. Thus p=1 mod 2bd and h=v2(p+1)=1. Write p+1=2*5^w J with J the product of immediate ordinary children.

Use the preceding proved low-own-charge result: for every d>1|u, there exists an ordinary internal true root p of Q_d with w<=1+v5(phi(d)), J>1. This holds for all even a, including b=2 and all mixed d and prime powers; no restriction on 5|d. This is an inherited paper-level theorem, not a new Lean verification. For b>=4 the valuation identity is v5(Q_d-1)=1+v5(phi(d)); for b=2 and mixed d it follows from Q_d=Phi_d(-4) and Phi_d(1)=1. The prime-power signed factor argument for b=2, including the earlier exceptional q=4,19 mod25, was proved in signed-binary-low-charge-20261215. These earlier proofs are credited explicitly. All results below use only this selection theorem, exact order, and elementary arithmetic.

## 2. Removing the large five-part of the totient

For ANY such low-charge root in packet d>1, set C=(J5^w-1)/d. The row equation and exact order give C a positive multiple of b, so
    J5^w=1+C d, C>=b>=2.
The product J is odd, coprime to 5, and J>=3. If 5|d, this equation forces w=0, hence J>bd. This case immediately satisfies every bound below.

Assume 5 does not divide d. Write d=prod_(i=1..r) q_i^j_i, r=omega(d)>=1. Write q_i=1+c_i5^k_i, k_i=v5(q_i-1), c_i even>=2 and prime to 5. Sort k_1<=...<=k_r. Set A=prod q_i^(j_i-1), l=sum k_i, U=A prod c_i. Thus phi(d)=5^l U, v5(phi(d))=l, U>=2^r. Since w<=l+1 and phi(d)<d,
    C U < 5 J,       2^r <= U < 5J/C <= 5J/2.            (1)
This is the key cancellation of the moving five-adic part of phi(d); no bound on individual primes is assumed.

Put S_i=sum_(j<=i) k_j, S_0=0 and P_i=1+C A prod_(j<=i) q_j for 0<=i<=r. Every later prime is 1 mod 5^k_(i+1), so
    5^min(w,k_(i+1)) divides P_i             (i<r).       (2)
Crucially P_i is strictly positive, not zero or an unprotected signed sum. As q_j/(c_j5^k_j)<=3/2, using (1),
    P_i <= (1+5J(3/2)^r)*5^S_i = 5^(H+S_i),
    H=log_5(1+5J(3/2)^r).
Combining with (2) gives min(w,k_(i+1))<=H+S_i.

Start S_0=0. If w<=H+S_i, stop. Otherwise k_(i+1)<=H+S_i, whence S_(i+1)<=2S_i+H. Thus at every step before stopping S_i<=(2^i-1)H. If no earlier stop, P_r=J5^w>=5^w, so w<=H+S_r. In every case
    w<=2^r H,
    bd<=Cd=J5^w-1 < J[1+5J(3/2)^r]^(2^r).               (3)
By (1), (3/2)^r<=2^r<5J/2, and 1+(25/2)J^2<=13J^2<=J^5 for J>=3. Therefore
    bd < J(13J^2)^(3J),
    bd < J^(6*2^r).                                     (4)
Both inequalities also hold in the earlier 5|d case. These are effective single-root bounds, independent of the total transfer X and e. They improve the old elementary lower bound J>(bd)/5^(1+v5(phi(d))) precisely where the latter could fail to grow. They do not assert an absolute upper bound on J.

## 3. Sharper prime-power bound

If d=q^j with q!=5 then l=k=v5(q-1), d=1 mod 5^k. The equation J5^w=1+Cd gives 5^min(w,k)|C+1. Since w<=k+1, it follows that
    5^w<=5(C+1).
Consequently d < 5J(1+1/C) <= (15/2)J. Also (1) implies C<5J/2, because U>=2. Hence
    bd < 5J(C+1) < 5J(5J/2+1) <= (85/6)J^2 <15J^2.
(The penultimate inequality uses J>=3.) For q=5, J>bd already. Thus for every prime-power packet in even a the selected low-charge internal root satisfies J>2d/15 and bd<15J^2. No finite search over q, j or b enters the proof.

## 4. Full-order and all-divisor consequences

Apply (4) to d=u when u>1. In an even-a H2 solution this gives a root of exact order 2a and immediate child product J with a<J(13J^2)^(3J), and a<15J^2 if u is a prime power. If u=1 and b>=4, the base 2^b+1 is 2 mod5, is squarefree ordinary, and cannot be a product of -1 mod5 roots. Some root has w=0, h=1 and J=(p+1)/2>=b+1. It satisfies the same general bound (indeed a<J). The only other even case a=2 has X=1,Y=2 and at most two ordinary primes; for e>=2 its abundance is at most (5/4)(26/25)(4/3)(8/7)=208/105<2, so it is outside H2.

Define M2 as the product of all immediate ordinary child labels of all true binary roots (not the critical vertex count used in other reports). Child sets of distinct true roots are disjoint, hence the selected J_d for distinct d are factors of M2 with disjoint prime supports. From (4),
    ln M2 >= sum_(d|u,d>1) ln J_d
           > (1/6) sum_(d|u,d>1) 2^(-omega(d)) ln(bd)   (u>1).
If u=prod q^k_q and Z=prod(1+k_q/2), elementary divisor summation gives
    sum_(d|u) 2^(-omega(d))=Z,
    sum_(d|u) 2^(-omega(d))ln d
      =Z sum_(q|u) [k_q(k_q+1)/(2(k_q+2))]ln q
      >= (Z/3)ln u.
Therefore
    ln M2 > ((Z-1)/6)ln b + (Z/18)ln u.
In particular for squarefree u with r distinct primes the factor Z=(3/2)^r multiplies ln u. In addition summing the sharper prime-power estimate gives M2> (2/15)^Omega(u) prod_q q^(k_q(k_q+1)/2). These strengthen the allocation of child mass to packets; the latter prime-power estimate alone should not be confused with the stronger prior H2 linear global bound a<M2. No uniform bound on M2, J, a or e has been established.

## 5. Verification and provenance

Executed standard-library Python check.py twice in current runtime, identical outputs:
{"congruence_profiles":25471,"known_full_order_roots":3,"lattice_identities":868,"packet_valuations":525,"prefix_divisibilities":40472,"prime_power_bounds":8333,"signed_prime_power_quotients":71}
PASS: exact arithmetic checks only; not an exhaustive search or an H2 proof.
SHA256 check.py 5d39db572630a249171d2089e47e3db3de2ec04fe6fad1874f5931b532acef4a; check.log 8ea942e3ed0aef1ffc690dc1cc5d2ac9ea35ce4e807d4208bd5d5cbd047a673f. Counts overlap; synthetic congruence profiles need not be prime or actual UPNs. Direct exact packet checks are regressions of the inherited valuation identities, not formal verification of them. Known controls a=6,e=1 and a=18,e=4 lie outside H2.

Prior research:
- cyclotomic-valuation-20261215, commit e1d3bd568405b71c0b49146e98923a7dbf545c3d;
- signed-binary-low-charge-20261215, commit c61ab2cc86c7b7a4457427db5f4876d3eb7c97de;
- linear-binary-child-mass-20261207, commit ee07c144ba4ad794ccab7e16f2329d3133a6d55e (stronger already known global all-root product bound);
- child-product-20261203, all-packet-cut-20261204, joint-lattice-entropy-20261214, superquadratic-order-child-mass-20261211 (targeted comparison, no archive-wide reproof/priority assertion).
Original https://www.erdosproblems.com/1052 and official https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 could not be fetched live this turn. Relevant literal official definition is preserved in h2-further-proof-20261207/TARGET_H2.txt, read in this turn. No new Lean check, official submission or closure. Odd a full-order mixed-index selection and unrestricted upper bounds remain open. No new actual UPN.
