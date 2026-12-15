# Unilateral multiplier-two block bound for actual source forests
2026-12-15 JST. M: paper proof using the classical real-field Matveev theorem. C: exact arithmetic regression tests only. No Lean compilation, official submission or new closed official node. Target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 (both parities, no restriction on a or e besides exact balance in the new implication). Start main c61ab2cc86c7b7a4457427db5f4876d3eb7c97de. Comparison: merged PR 169273 bounds max(a,e) from global leaves and exceptions by an elementary recurrence; the result below bounds each source independently from its own block count, by signed endpoint compression and Matveev. Exceptional-defect-checkpoints-20261209 already uses Matveev on individual prefix rows; here no bound on the number of vertices in a pure block and no low-defect envelope is imposed. Not an archive-wide novelty assertion.

## 1. Exact source accounting
Let n be an even unitary perfect number, f_r=v_r(n), S={2} union {odd r:f_r>=2}, and P the ordinary odd primes (f_r=1). Every ordinary prime has exactly one supplier in the identity prod(r^f_r+1)=2n. Ordinary edges go from larger primes to smaller ones. Thus the ordinary vertices partition into complete forests P_q owned by sources q in S. Put c(q,r)=v_r(q^f_q+1)+sum_(p in P_q) v_r(p+1). Cancellation gives

    T_q=(1+q^(-f_q)) prod_(p in P_q)(1+1/p)
       =prod_(r in S) r^b(q,r), b(q,r)=c(q,r)-f_q*[r=q].

In particular every T_q>1 and prod T_q=2. No source charge is bounded a priori.

Retain an ordinary edge parent p to child u exactly when p+1=2u. Its maximal paths are disjoint, possibly singletons. Let D_q be their number. A start is a leaf or an internal vertex without such a child. If L_q is the actual leaf count and K_q counts nonleaves whose full S-smooth multiplier differs from 2, then D_q<=2L_q+K_q (branch vertices <=L_q). This counts branching multiplier-two vertices separately, not as official K. For S={2,5}, L_q,K_q are the restrictions of the exact PR169273 definitions to P_q.

For a path from smallest label t to largest label u, its primes are 2^i(t-1)+1. The exact path product is ((t+1)/(t-1))*((u-1)/u). Also the path has at most t-2 edges: at i=t-1 Fermat's little theorem would give a larger multiple of t. Hence u<=t*2^t. In particular this compression retains only two rational factors per block, regardless of length.

## 2. Signed near-one factor lemma
For fixed nonempty finite prime alphabet S, write s=|S| and set

    L=4*30^(s+4)*(s+1)^5*prod_(r in S) ceil(log2 r).

Suppose T=prod r^b_r equals a product of m>=1 positive factors each of the forms (t+1)/t, (t+1)/(t-1), (t-1)/t, with integer t>=2. Put E=max(2,max |b_r|), W=2+ceil(log2 E), U=4m*3^m, C=ceil(log2(2U)), A=1+L+C. Then

    E <= (1+L*W+C)^m,    E <= [A*(3+4m)]^(2m).                 (1)

Proof. Order the labels t_1<=...<=t_m, allowing ties. P_j is the product of the first j factors; s_j=1+ceil(log2 H(P_j)), where H(x/y)=max(x,y) in lowest terms. s_0=1. At the first j with P_j=T (exists since P_m=T), height and unique factorization give max|b_r|<=log2 H(P_j)<=s_j. For every preceding j, Matveev applied to T/P_j-1, with at most s+1 rational bases, gives |T/P_j-1|>2^(-L*W*s_j). The logarithmic heights and absolute logarithms of the rational bases are bounded by their binary logarithmic heights, with an extra 1 for P_j. Omit zero exponents and a factor 1. The degree is 1, B=2E, and L above dominates 1.4*30^(k+3)*k^4.5/ln(2) times the source height product for k<=s+1. Thus no independence of the rational bases is assumed; nonzero follows from the first-equality choice.

Each factor lies in [1/2,3] and differs from 1 by at most 4/t. A telescoping product estimate, without a sign assumption, gives |T/P_j-1|<=U/t_(j+1). Hence ceil(log2(t_(j+1)+1))<=L*W*s_j+C, and height submultiplicativity yields s_(j+1)<=(1+L*W+C)*s_j. At the first equality we obtain the first inequality (1), also valid if E=2 since the right side exceeds 2. For the explicit bound, 1+L*W+C<=A*W. Put v=ln E/(2m). Since W<=3+2 ln E and v exp(-v)<=1, W^m <= (3+4m)^m sqrt(E). Divide by sqrt(E) and square. QED.

This treats exact intermediate cancellations: no application of Matveev to zero. Mixed signs from upper endpoints are not replaced by positive increments.

## 3. Unilateral bound on a source exponent and all its ordinary vertices
Apply (1) to the 2D_q+1 factors in the compressed source product. For D_q<=D0 use m=2D0+1 in the upper bounds (pad with bounds, not fake ordinary vertices), E_*=[(1+L+C)*(3+4m)]^(2m), H0=E_* sum_(r in S) ceil(log2 r). Then every row signed exponent has |b(q,r)|<=E_* and log2 H(T_q)<=H0.

To bound the actual component and labels, return to the D_q full block products and the source factor, all strictly >1. Order these by their lower label (smallest block prime or q^f_q). For the partial product R_j before the last term, T_q/R_j>1, hence T_q/R_j-1>=2^(-H0-log2 H(R_j)), by rational integrality. Each whole block product is <=(t+1)/(t-1), so the same tail estimate with U above gives the next lower label t<=U*2^(H0+log2 H(R_j)). Moreover a full block has binary logarithmic height <=log2(t+1)+log2 u<=3t, since u<=t*2^t. The source factor has height <=log2(t+1)<=3t. Define V_0=0 and V_(j+1)=V_j+3U*2^(H0+V_j). Inductively log2 H(R_j)<=V_j. In particular every lower label <=B0=U*2^(H0+V_D0), and every upper endpoint <=B0*2^B0. Therefore

    f_q <= ceil(log2 U)+H0+V_D0,
    all ordinary labels in P_q <= B0*2^B0.                    (2)

No complexity, exponent, or vertex-size bound in ANY other source forest was used. For fixed S this gives explicit effective unilateral bounds. The large constants are theoretical, not intended for numerical enumeration.

## 4. Original H2 and broader implications
For S={2,5}, X=c(2,5), Y=sum_(p in P_5)v2(p+1), the exact row targets are T_2=5^X/2^Y and T_5=2^(Y+1)/5^X, since v2(5^e+1)=1. Both lie in (1,2), so X>=1, Y=floor(X log2 5). If D_2 is uniformly bounded, (2) bounds a, even if D_5 is unbounded. If D_5 is uniformly bounded, (2) bounds e and the two cross charges, not by itself a. Along ANY actual sequence with a->infinity, D_2->infinity; along a sequence with e->infinity, D_5->infinity. For X->infinity, the first inequality (1) with m=2D_q+1 gives on EACH side

    D_q >= (1/2-o(1))*ln X/ln ln X.

Indeed E=max(2,X,Y or Y+1) is comparable to X. If m>ln E the claim is immediate; otherwise C=O(m), W=O(ln E), and ln(1+L W+C)<=ln ln E+O_S(1). This is a restriction on actual forest complexity, not a bound on global L or K. If L<=L0, the local K_q must satisfy K_q>=D_q-2L0. Both parities of e are preserved. All congruence restrictions of the original H2 are unused, so the same conditional implication applies to siblings including 8|e.

For an arbitrary fixed S, the row result applies to every repeated source and to 2, without bounding any of their exponents. If S is allowed to move, the constants in (1)-(2) depend on S; no uniform bound is claimed. Separately, the elementary positive-factor argument applies directly to prod T_q=2 if |S|+sum D_q is bounded, even when S moves: use H0=1, one factor per prime-power source and per full block. It bounds all source prime powers and ordinary primes, hence gives finiteness of that subfamily. This does not assume fixed repeated base values. No claim of full Erdős 1052, or of either official child, follows until a unilateral complexity bound or another contradiction is obtained.

## References and verification
Matveev multiplicative-form theorem, e.g. Theorem 2 in https://hrcak.srce.hr/en/file/485505 (Math. Commun. 30 (2025), 171-177); original Matveev 2000. Official target https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; merged reduction https://github.com/lefttosolve2/open-math-agents/pull/169273 (2026-12-05 00:05:04 UTC). Prior prefix approach https://github.com/miracleyacchi-lab/open-math-research/blob/c61ab2cc86c7b7a4457427db5f4876d3eb7c97de/Erdos1052/Reports/exceptional-defect-checkpoints-20261209/PROOF.md . check.py and independent.js test the exact row identities, forest partition, path formula, height and rational gap inequalities; they do not test the external theorem or verify the conjecture. No proof merge.
