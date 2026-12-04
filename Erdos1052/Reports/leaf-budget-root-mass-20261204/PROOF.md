# Leaf-budget root mass and aggregate exponent caps (2026-12-04)

Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Original H2 OPEN. This is a self-contained condensed mathematical report; the longer local original also records comparisons with earlier work. No assumed universal bound on roots, leaves, residuals, X, a or e.

## Exact setting
For the actual balance E: (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p, a,e>=1, P distinct ordinary primes outside {2,5}. Ordinary valuation one gives unique supply including the two sources, and descending edges strictly decrease labels. Thus ordinary roots have disjoint complete descendant trees. Write h_p=v2(p+1)>=1, w_p=v5(p+1)>=0. For a collection of complete root trees put V=sum h, W=sum w, r=root count, R=root product, F=prod(1+1/p). Cancellation gives RF=2^V5^W, F<2. Let c=v5(2^a+1), X=c+sum_{D2} w, Y=sum_{D5} h. Exact source identities give 2^Y<5^X<2^(Y+1), X<=e,Y<=a, V2=a-Y,W2=X-c,V5=Y,W5=e-X. The inherited c<=2 also follows because ord_125(2)=100 (2^50=-1 mod125, 2^20!=1), so 125|2^a+1 implies a=50 mod100. Both 41,101 would divide the source and their successors would both supply3, contradiction. Thus full ordinary root masses exceed a-5 bits and e-1 base-five digits.

## Independent counting leaves (new)
Select any one leaf from each disjoint tree, independently of all subsequent choices of marked vertices. Pure leaves 2^h-1 have distinct prime exponents h, so their number P0<=pi(T)+V/T for any real T>=1. Mixed leaves 2^h5^w-1 yield distinct positive integer pairs (h,w), coordinate sums <=V,W. If M is their count, M<=min(V,W). For M>0, sort t_i=W h_i+V w_i increasingly. The i disjoint unit rectangles (h_j-1,h_j] x (w_j-1,w_j] for j<=i fit inside W x+V y<=t_i in the nonnegative quadrant. Hence i<=t_i^2/(2VW). Consequently
  2VW >= sum t_i >= sqrt(2VW) sum sqrt(i) >= (2/3)sqrt(2VW) M^(3/2).
Square and divide by VW>0: **2M^3<=9VW** (also true at M=0).
Therefore r<=pi(T)+V/T+min(V,W,(9VW/2)^(1/3)).

For roots p<2^H (H integer>=1), chosen descendant leaves satisfy h+2w<=H. Put J=floor((H-1)/2). Pure count<=pi(H); mixed count<=J(H-1-J). If M pairs have at most b copies of each positive coordinate and M=bk+t,0<=t<b, the least sum of that coordinate is b*k*(k+1)/2+t*(k+1). Multiply by 2b and use t^2<=bt to obtain M^2+bM<=2b times the coordinate budget. Apply b=H for w and b=J for h (if J=0 there are no mixed leaves). Thus with
  M_H=min(V,W,floor((H-1)^2/4),floor((9VW/2)^(1/3)),
      max{j>=0:j^2+Hj<=2HW},max{j>=0:j^2+Jj<=2JV}),
and M_H=0 if J=0, **log2 prod_{p<2^H}p<=H(pi(H)+M_H)**. Valid for any disjoint union of complete root trees; use each budget only once. Roots above threshold unrestricted.

## Arbitrary affine marks (inherited mechanism, rederived)
For beta in {2,5} and roots dividing beta^n+1, select any one vertex per complete tree, own-base exponent H_s (h or w respectively). Let L_s=1+sum of own-base exponents outside this mark + kappa*sum of other-base exponents, kappa=3 (beta2),1 (beta5), B=sum L_s. The mark need not be a leaf and need not coincide with the counting leaf. Each subtree label is less than the product of its smooth multipliers. At the mark write C0 beta^H_s-1. Along the path to the root multiply by the actual ancestor multiplier and all sibling labels, then subtract1; this yields p=C beta^H_s-D with C<=beta^(L_s-1) and 1<=D<2C, because the ratio D/C starts <=1 and each step adds 1/C_i with C_i growing at least by factors2. For H_s>=2 choose j nearest n/H_s, n=jH_s+rho, |rho|<=H_s/2. Then p divides the positive integer beta^max(rho,0) D^j + beta^max(-rho,0) C^j, at most beta^(jL_s+|rho|+1). No invertibility of C assumed. Since p>beta^(H_s-1), obtain H_s^2<=2nL_s+(2L_s+4)H_s, and H_s<=6L_s+sqrt(2nL_s) (also true for H_s=0,1). Summing log_beta p<7L_s+sqrt(2nL_s) and Cauchy:
  log_beta R<7B+sqrt(2nrB).
Since B>=r>=1, if rB<=n/16, RHS<=13n/16<n-5 for n>=64. Full sources thus satisfy n<16rB. If log_beta R>=n/3 and rB<=n/64, RHS<=19n/64<n/3, contradiction. Such packets satisfy n<64rB. Proper odd quotients (beta^n+1)/(beta^d+1), n/d>=3 odd, n>=64 qualify: quotient>beta^(n-d)/2 and removal of exceptional factors loses <5 binary digits or <1 five digit. Each signed half at a=2s, s odd, a>=64 qualifies since factor>=2^(s-1), ordinary root mass>s-6>=a/3. No condition on e parity.

## New upper-bound alternatives
Elementary pi(T)<=9T/log2 T for T>=16: central binomial coefficients bound prime products in dyadic intervals, sum gives theta(T)<4T (base2 logs), split at sqrt(T), and use log2 T<=sqrt(T). For n=a>=64 take T=sqrt(a log2 a), V<=a,W<=X, obtaining
  r<=19 sqrt(a/log2 a)+(9aX/2)^(1/3).
K0=16 for full binary,64 for qualifying packets at n=a (including each signed half). Then a<K0 B times RHS; at least one summand exceeds a/2. Thus
  **a log2 a < (38 K0 B)^2 OR a^2 < 36 K0^3 B^3 X**.
Consequently a<max(64,B+1,(38K0B)^2/log2(max(2,B)),sqrt(36K0^3 B^3 X)), by splitting a<B+1 or not. At bounded X this gives O_X(B^2/log(B+2)). This improves the earlier aggregate O(B^2 log B) cap for these packets and arbitrary marks, not for arbitrary tiny-mass primitive packets. Earlier order-affine-dispersion low-residual counts are separate.

If B<=C sqrt(a), C>=1 fixed integer, and 36K0^3 C^3 X<=sqrt(a), the second alternative is impossible, so a<2^((38K0 C)^2). With X<=X0 this yields a<max(2^((38K0 C)^2),(36K0^3 C^3 X0)^2+1). In the full binary case constants 369664 C^2 and 147456 C^3 X0. At bounded X, any escaping sequence needs B=Omega(sqrt(a log a)) even with arbitrary internal marks, since the second alternative would imply B>=constant*a^(2/3). Both B=o(sqrt(a log a)) and B^3 X=o(a^2) cannot hold in a divergent sequence. This excludes some growing-X classes, but their required residual controls are not proved uniformly.

Other source packets with upper index n>=64 have V<=4n by RF<2(beta^n+1). Same count gives r<=22 sqrt(n/log2 n)+(9VW/2)^(1/3); therefore n log2 n<(44K0 B)^2 OR n^3<36K0^3 B^3 VW with K0=16 (full) or64 (mass>=n/3). Five full source uses V=Y,W=e-X. If this bounds e it bounds X; binary diffuse branch remains.

For a mass>=n/3 packet with all roots <2^H, the low mass theorem implies n<=3H(pi(H)+M_H)<=3H(H+(H-1)^2/4)<=3H^3/2 for H>=4. For H<=3, n<=36. Thus H<=C n^theta, theta<1/3 yields n<=max(64,(2C^3)^(1/(1-3theta))). This is a smooth-source conditional cap only. For full binary H>=4,H^3<=a, the roots >=2^H carry >a/2-5 bits even without smoothness assumptions.

## Verification and limitations
Starting ledger 5d71d1494b338a94343109a1eb4946ff95d05ee0, exact H2 snapshot b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Read source pointer, workflow, verification instructions and active imports, compared aggregate-affine, order-affine-dispersion, successor-cyclotomic-charge, entropy-packet, recurrent-path and multiray records; no exhaustive archival audit or priority assertion. Ford's sieve for p-1 closure is not applied to p+1 forests. No new analytic input.

audit.py (SymPy 1.14) and independent.py actually executed twice each, byte-identical JSON: 2000 random pair sets, 9 admissible small source controls (not H2 solutions), 25 affine marks,207 low-root cutoffs,6 modular checks; independent 65536 grid subsets,131072 coordinate packing checks,7068 integer mass contradiction checks. These are finite regression checks, not proofs of the universal statements. Exact local script/result blobs in this directory, original longer manuscript in local archive. Four Lean arithmetic helpers only, imported at ca1e1aa3940612c9c6278333a1dee1bfea9008fd. Local Lean/lake absent. CI separately checked; never count candidate files as kernel accepted without success. Pinned commands lake build --wfail; lake env leanchecker ResearchVerification; lake env lean ResearchVerification/Erdos1052/LeafBudgetRootMassArithmetic.lean. Original H2 unproved; both bounded X with dispersed residual and unbounded X remain. No official submission, assignment change or old-repository operation.
