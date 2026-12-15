# Incomparable mass at marked rows/repetitions; exact cancellation classification
2026-12-15 JST. Exact assigned single-five odd-a H2. Continues reduced-repeat-support-gap-20261215. Substantive extension: for any individual selected repetition with ANY word length, a direct source congruence forces own height to be supported by INCOMPARABLE subforest mass, not by its huge descendants/ancestors. Classify exceptional exact cancellation, eliminating it for all odd a not a proper prime power. Includes ordinary singleton rows in same chain budget; fixed r comparable marks force asymptotic outside fraction 1/(r+1), not 2^-r, with NO leaf cap. No absolute bound on X/a/e.

## 1. Exact setup
In inherited odd-a single-five H2, a>=5 (a=3 would put 3^2 in ordinary source), e even, n=2^a5^e prod p. Distinct ordinary prime labels outside 2,5 supply uniquely in
 (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod p.
Rows p+1=2^h5^w prod children, h>=1,w>=0. Isolated binary root 3; all other ordinary labels 1 mod3, multipliers -1 mod3. In particular 2^a+1 squarefree, 5-free, exactly one 3. Exact source R, total product D=b^H c^W:
 binary minus3: b=2,c=5,d=3,n0=a,R=(2^a+1)/3,H=a-Y-2,W=X;
 five full: b=5,c=2,d=2,n0=e,R=(5^e+1)/2,H=e-X,W=Y.
2^Y<5^X<2^(Y+1), D<b^n0, R=(b^n0+1)/d. X total binary w, Y total five h. All ancestry is rootward. Source forest is full and complete (after isolated3 deletion). No size bounds assumed.

For a marked ordinary vertex v, OR an entire contiguous unary repeated block, its ancestors exclude the marked vertex/block itself. At each ancestor row follow the one child leading to the mark; write its multiplier along this path as b^u c^w J where J is product of all OTHER immediate child labels. Define A product of these multipliers, C the affine intercept of the resulting path map x -> A x-C, so 0<=C<A (empty path A=1,C=0), by induction since multipliers>=2. P denotes product of true roots OTHER than the root of this path. Let U_A,W_A be own and opposite smooth exponents in strict ancestor rows; A=b^U_A c^W_A J_A (J_A product of the side child labels). Let H_parallel,W_parallel be total smooth exponents of the whole incomparable region (other root trees and all those side subtrees). They exclude strict ancestors, marked row/block, and all strict descendants. Exact subtree identities give
 P J_A <= b^H_parallel c^W_parallel.
Indeed product of multiplier over any complete subtree equals root label times product of (1+1/p) over its rows. The inequality does not require bounded depth, mass or leaves. In particular the opposite charges W_parallel,W_A and those within the mark are disjoint portions of W.

## 2. A single ordinary row (no repetitions)
Let own exponent of row v be u (h for binary, w for five). Then v=-1 mod b^u. The source equation gives
 dR=dP(Av-C)=b^n0+1.
Thus b^(U_A+u) divides dP(A+C)+1 because A(v+1) is divisible by that power, and U_A+u<=H<n0. The integer dP(A+C)+1 is strictly positive, and C<A. Hence
 b^(U_A+u) <= dP(A+C)+1 <= (2d+1)PA.
After cancelling b^U_A,
 u <= H_parallel + (W_parallel+W_A) log_b c + log_b(2d+1).       (1)
This is local: neither any own charges nor opposite charges within the marked subtree can pay for the right-hand side. In particular arbitrary comparable own charges (above or below) cannot pay for u. A weaker version with W total is immediate. This elementary affine ancestor argument is related to older ancestor-charge gap and near-tight dispersion results; the main increment below is repeat classification and mixed chain budget.

## 3. A single repeated block, arbitrary word length
Let m_1,...,m_t be smooth even unary multipliers of a repeated word, k>=2 repeats, M=prod m_i, V=sum suffix products as in predecessor. Reduce theta=V/(M-1)=U/G, gcd(U,G)=1, 0<U<=G. No condition on divisibility of G by3. Input ordinary prime q, top p, Z=M^k, block own/opposite heights u=v_b(Z),w=v_c(Z).
 p=Z(q-theta)+theta.
Writing R=P(Ap-C), multiply by dG:
 G(b^n0+1)=dP A Z(Gq-U)+dL, L=P(AU-GC).                     (2)
Thus b^(U_A+u) | dL-G. If dL-G!=0, use |theta-C/A|<=1:
 b^(U_A+u)<=|dL-G|<=d PGA |theta-C/A|+G <=(d+1)GPA.
Consequently
 u <= H_parallel+(W_parallel+W_A)log_b c+log_b((d+1)G).
Since G<=M=b^(u/k)c^(w/k), we have the stronger local statement
 (1-1/k)u <= H_parallel+
    (W_parallel+W_A+w/k)log_b c+log_b(d+1).                 (3)
In particular the right side is <=H_parallel+W log_b c+log_b(d+1). Contrary to the previous single-block global bound, all own mass of comparable ancestors and descendants is now absent. This uses the exact local affine intercept (no norm estimate which grows with the whole unmarked forest).

If dL=G (exact cancellation), then dP|G. Put g0=G/(dP). The equality AU-GC=g0 and gcd(U,G)=1 imply g0|A. Equation (2) reduces to
                  (A/g0) Z (Gq-U)=b^n0.                    (4)
All factors are positive integers (q>=3,0<U<=G). Hence Z is a pure power of b, i.e. w=0. Thus no exact cancellation for a genuinely cross-charged repeat. For full five source d=2, G odd since M even, so exact cancellation is impossible for ALL templates, even w=0. For binary, it is impossible when 3∤G, recovering previous admissibility. We now classify even when 3|G.

## 4. Odd binary exponent: classify exact cancellation completely as NECESSARY conditions
Suppose exact cancellation in binary. By (4), M=2^t0 with t0 positive integer (t0 is total height of one template, not its number of letters); G divides 2^t0-1. Since dP=3P divides G, S=3P divides 2^t0-1. The full binary source 2^a+1=S*r0, where r0 is the true root of the chosen path, a prime >3. Hence S is squarefree. Let g=gcd(a,t0). Since S divisible3, t0 even. For each prime p|S, ord_p(2) divides both 2a and t0 but not a; gcd(2a,t0)=2g because a odd and t0 even. Thus 2^g=-1 mod p. By squarefreeness S|2^g+1. Also g|a, a/g odd, so 2^g+1|2^a+1=S*r0. Since k*t0<=H<a, g<a and consequently
                   S=2^g+1, r0=(2^a+1)/(2^g+1).           (5)
Indeed 2^g+1 is a strict divisor of S*r0 and a multiple of S.

For every proper divisor f|a, f<=a/3. Also g<=a/3. For a>=5, a-g-f>=2 (integer), so r0>2^(a-g-1)>=2^(f+1)>2^f+1. But 2^f+1|2^a+1, hence cannot contain r0. Thus 2^f+1|S=2^g+1. Division of g by f gives g=q0 f+s,0<=s<f; reducing 2^g+1 mod 2^f+1 gives (-1)^q0 2^s+1, of absolute value strictly less than modulus, so divisibility forces s=0,q0 odd. Thus f|g for EVERY proper f|a. Their lcm equals a if a has two or more distinct prime factors. Contradiction g<a. Therefore a=ell^alpha, ell odd prime, alpha>=1, and g=a/ell (largest proper divisor divides g, g proper).

If alpha=1, g=1 and (5) gives S=3, P=1, so precisely one nonbase binary true root r0. This is impossible in exact odd-a H2: if r0=(2^a+1)/3 then r0=3 mod8, row dyadic h=2; ordinary other labels are1 mod3, isolated3 already supplied, so h+w odd implies w odd positive. But r0+1=(2^a+4)/3 is 5-free since a odd, contradiction. This also rederives the previously established at-least-two nonbase roots (odd-plus-divisor-20261207, corrected report).

Therefore the ONLY possible exact-cancellation regime satisfies ALL of:
 a=ell^alpha, alpha>=2;
 selected repeat PURE binary, t0 multiple 2a/ell, k*t0<a, so k<ell/2;
 r0=(2^a+1)/(2^(a/ell)+1) prime, all other source roots compose 2^(a/ell)+1 including3;
 3P|G|M-1 and A/g0, Gq-U powers of2.
No sufficiency or actual realization claimed. In particular cancellation is ruled out for PRIME a, for composite a with >=2 distinct primes, for all mixed repeat words, and for every k>=ell/2 on the remaining prime-power branch. On a fixed exponent-prime axis ell, any sufficiently long repeat satisfies (3). No Zsigmondy/Artin or other external unproved premise is used. Even-length template previously ineligible, e.g. (2,32), M64,V33,G21, now admissible on prime a: exact cancellation itself excluded rather than assuming gcd(G,3)=1. Local prime path [9241,18481,591391,1182781,37848991] realizes two such repeats but is NOT an H2 forest or witness.

## 5. Mixed comparable chain of marked rows/blocks
Select any r>=1 DISJOINT marked objects on one ancestor path, each either ordinary singleton or unary repeated block satisfying noncancellation (3). No restriction on unselected vertices or leaves. Give singleton weight lambda_i=1 and repeated weight lambda_i=1-1/k_i. Let T=sum own heights u_i of marks, H0=H-T total unmarked own height; W opposite total unchanged.
All marked objects comparable, so the incomparable region of ANY mark contains no other marked object; H_parallel<=H0. Equations (1),(3) with common L=W log_b c+log_b(2d+1) give lambda_i u_i<=H0+L. Put J=sum_i 1/lambda_i, obtaining
               H0 >= (H-J L)/(1+J).                        (6)
Equivalently T<=J(H0+L). For five source H=e-X,W=Y and Y log_5 2<X,d=2, so L<X+1. Thus
               e < (1+J)(X+H0)+J.                          (7)
For r singletons J=r, no repeat assumptions. For mixed chain with each repeat count tending to infinity, J->r. On ANY sequence e/X->infinity (necessarily e->infinity) with fixed r, singleton marks and repeat counts tending to infinity, (7) forces
                   liminf H0/e >= 1/(r+1).
No assumption whatsoever on total leaf count, unmarked-word count/length, or pure side subforests. This improves the previous 2^-r outside fraction for arbitrary selected blocks when they lie on a common path; does NOT supersede the unrestricted-topology bound. Similarly in binary on the noncancellation regime if a/X->infinity, H/a->1,L/a->0, get liminf H0/a>=1/(r+1).

Moreover in the skew five regime e/X->infinity, for ANY repeat with own height >=delta*e, (3) forces incomparable own mass >=(1-1/k)delta*e-O(X+1); thus a macroscopic repeat requires OTHER BRANCH mass (not simply own ancestors/descendants), even if e or X unbounded. For k->infinity this is >=delta*e-o(e); in particular no repetition carries a positive fraction of e while all incomparable mass=o(e). For singleton same with coefficient1 by (1). The comparable-chain bound and local incomparable constraint are restrictions in the remaining problem; they do NOT bound the number of marks, branches, charge, or a. Many dispersed/irregular small rows remain possible.

## 6. Sources and scope
- Exact preceding reduced-denominator support gaps (immutable): https://github.com/miracleyacchi-lab/open-math-research/blob/18362c17686f72c35ef0f58131a08f67986e8aa9/Erdos1052/Reports/reduced-repeat-support-gap-20261215/PROOF.md
- Previously corrected at-least-two nonbase roots: https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/odd-plus-divisor-20261207
- Prior ancestor-charge inequalities: https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/ancestor-charge-gap-20261211
- Prior near-tight classification: https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/periodic-ancestor-dispersion-20261212
- Prior adic ideal coefficient budget (stronger asymptotic fixed-width five estimates, not superseded): https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/adic-ideal-coefficient-budget-20261214
- Shared LEDGER start blob 27a47e460b3f02d28027cec52695d31f1345fe99.
Targeted project overlap review, not an exhaustive prior art/priority audit. Paper-level necessary inequalities only. Original H2, absolute X, arbitrary odd a/e bounds remain OPEN. No Lean, official checker, submission. 

Actual regression: SymPy 1.14.0 and exact integer/rational arithmetic, two byte-identical logs. 24000 affine expansions, 23197 implanted repeat congruences (22841 nonzero, 356 zero), 23268 implanted singleton congruences, 532 exact algebraic cancellation controls outside ordinary odd-a row parity, 25 squarefree odd source factorizations / 1148 divisibility tests / 152 hits (149 prime-axis P=1, 3 proper prime-power cases), one local prime path with denominator21, 10000 mixed chain inequality profiles. The factorization tests establish no cutoff for arbitrary a; the universal classification above is proved algebraically. All fixtures except the local prime labels are arithmetic controls; none is asserted a full H2 solution. One initial planted-control check used floor division in place of rational evaluation, corrected before both final runs.
