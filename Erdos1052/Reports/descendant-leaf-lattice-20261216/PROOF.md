# Descendant leaf lattice: two-source root count and 5/3 exponent caps
2026-12-16 JST. Continuation of five-root-gcd-mass. New: distinct leaf lattice moments, separate pure/charged costs, a finite exact residue sieve improving the leading coefficient, simultaneous five/binary root counts and effective bounds for arbitrary descendant budgets. Conditional e,a=O(X^(5/3)) for linear descendant budgets, stronger than the former quadratic root-charge regime. No absolute X cap, no H2 closure or Lean submission.

## 1. Exact setting
Use established odd-a stratum, e=4 mod8, e>=41, X>=14, Y=floor(X log_2 5). Delete isolated 3 and complete five base 313->157->79. Five nonbase forest total H=Y-6, W=e-X-1; binary nonbase forest H2=a-Y-2, W2=X. Every ordinary row p+1=2^h5^w J, all labels distinct outside 2,5, all remaining labels 1 mod3, h+w odd. A true root is a root of a complete source forest, not an arbitrary leaf in a cut. Each true root's complete tree is disjoint from all other true root trees in both colors. Put D=sum w of all proper descendants of five true roots; T=sum h of all proper descendants of binary true roots. Let K=#positive-w internal five true roots as in prior report, R=#all internal nonbase binary true roots. No assumption on D,T or K,R.

## 2. Elementary planar moment bound
For any measurable set E in the first quadrant with area A>0 and finite first moments I_x,I_y, for s>0 put f=s*x+y/s. The sublevel triangle f<=sqrt(2A) has area A. Replacing any part outside it by missing part inside cannot increase integral of f (equal areas, threshold comparison). Triangle integral is (2A)^(3/2)/3, hence s I_x+I_y/s >= (2A)^(3/2)/3. Minimize over s>0 (positive moments) to get I_x I_y >= 2 A^3/9.

Every leaf p=2^h5^w-1 gives a distinct pair (h,w) with h+w odd. For L leaves use disjoint-interior rectangles [h-1,h+1] x [w,w+1]; same w forces h spacing >=2, different w have disjoint interiors. Area 2L, moments 2H_L, 2W_L+L. Thus
    L^3 <= (9/4) H_L (W_L+L/2).                         (1)
If all selected leaves have w>0 use rectangle [h-1,h+1] x [w-1,w] to get
    L_+^3 <= (9/4) H_+ (W_+-L_+/2).                      (2)
Pure leaves have w=0 and distinct odd h, so L_0^2<=H_0. Thus for ANY set of leaves with total budgets at most A,B (A=height, B=charge),
    L <= sqrt(A) + min(B, ((9/4) A B)^(1/3)).             (3)
A=0 or B=0 allowed. Sharper joint split cost H_0+H_+ <= A and W_+=W_L<=B, so
    L_0^2 + 4 L_+^3/[9(B-L_+/2)] <= A
when L_+>0, and the pure bound otherwise. This is an allocation constraint, not just independent overcounts.

## 3. Finite periodic sieve for charged leaves
If w>0 and gcd(h,w)>1 then 2^h5^w-1 factors as M^g-1 with M>=10,g>=2, so impossible for a prime. Take modulus m=65520, require h+w odd, not both divisible by any prime divisor of m, and 2^h5^w !=1 mod q for every prime q>2,q!=5,q-1|m. These are periodic restrictions on both exponents modulo m by Fermat. A charged prime leaf can fail the latter test only if p=q, and there are at most 45 exceptional distinct leaves (one per sieving prime). Exact bitset enumeration (see check.py, independent brute force at smaller moduli) yields 1,001,839,104 admissible ordered residue pairs out of m^2, density delta=986/4225. No assumption on independence of residue filters.

Partition first quadrant into half-open m by m blocks. Each block has r=delta*m^2 admissible residue pairs, and can be partitioned into r vertical strips of equal area 1/delta. Assign each admissible point to a different strip within the same block in any fixed order. For a set of L_* nonexceptional charged leaves, union of their strips has area L_*/delta, moments <= (H_*+m L_*)/delta and (W_*+m L_*)/delta. By the moment inequality,
    L_*^3 <= gamma (H_*+m L_*)(W_*+m L_*),
    gamma=(9/2)delta=4437/4225.                          (4)
This is effective for all finite budgets but additive terms mL_* may be large. In particular for any sequence X->infinity with A,B=O(X), (3) implies L=O(X^(2/3)), L_0=O(sqrt X), exceptional count O(1). Then uniformly for these sequences
    L^3 <= gamma A B + o(X^2).                         (5)
Proof: m fixed, L_*=O(X^(2/3)); adding m L_* to O(X) budgets gives error O(X^(5/3)), and L-L_*=O(sqrt X) changes cube by O(X^(11/6)), both o(X^2). (5) holds even if one budget is o(X). It improves leading 9/4 to 4437/4225, no extrapolation to growing modulus. Smaller m=2520 density 2917/11025, m=5040 density 599/2450, m=10080 density 2693/11025 independently checked as regressions. These are sieve overcounts; no primality claim for survivors.

## 4. Five-root budget: remove the linear root-count bound
Each of the K selected internal roots has at least one proper descendant leaf. Choose one per tree. Distinct, height sum <= H-K (the K roots have h=1), charge sum <= D; (3) gives
    K <= sqrt(H-K)+min(D, ((9/4)(H-K)D)^(1/3))
      <= sqrt H + ((9/4) H D)^(1/3).                     (6)
Also K<=H/2; if D=0, selected leaves are pure so K^2+K<=H. This needs no bound on tree depths, arities or the number of OTHER leaves. In fact can use actual descendant leaf charge instead of D on the RHS.

From prior report (exact root convex budget and BCZ leaf elimination), e<4(K+1)(X+D), and (K+1)(X+D)>=(1-o(1))e uniformly as e->infinity. For completeness elementary factor 4: ell=1+W_true_leaf, W_true_leaf<e log_5 2<7e/16; e>=44 (4 mod8, >=41). B=X+D, U=e-ell-B, K<=U/2. Thus e-ell-K/7>=13(e-ell)/14>e/2 from e>=44. Prior convex bound (e-ell-K/7)^2<=((K+1)e-ell-2K/7)B implies e<4(K+1)B. K=0 directly B=e-ell>e/2.
Combine:
    e < 4(X+D)[1+sqrt(H)+((9/4)H D)^(1/3)] .           (7)
For any fixed c>=0, D<=c X entails e=O_c(X^(5/3)), improving former O_c(X^2). If D=0, e=O(X^(3/2)); more generally D=O(sqrt X) yields same upper order. Using (5) and H<=lambda X, lambda=log_2 5, if D/X->d finite and X->infinity, then
    e <= [(1+d)(gamma lambda d)^(1/3)+o(1)] X^(5/3).
For d=0 the statement reads e=o(X^(5/3)), with (7) keeping small-budget dependence. If e/X^(5/3)->infinity, (7) forces D/X->infinity. With prior BCZ asymptotic and (6), D>>X implies K+1 <= (1+o(1))((9/4)H D)^(1/3), hence along such a sequence
    D >= (1-o(1)) (4/(9 lambda))^(1/4) e^(3/4) X^(-1/4).
No upper bound on D in terms of X alone is claimed.

## 5. Binary analogue using residual denominator and singleton leaf cost
A nonbase binary true leaf root p=2^h5^w-1 must have w>0: if w=0, primality of 2^h-1 gives prime h, and p>3 forces h odd, so ord_p(2)=h odd contradicts p|2^a+1. If h>=3 then p=7 mod8, hence 2 is a quadratic residue mod p and ord_p(2) divides odd (p-1)/2, again impossible. Thus h=1 or2, uniquely determined by parity of w since h+w odd. Their charges w are distinct positive integers. If S=#nonbase binary true leaf roots, h_L=sum their h, then S(S+1)/2<=X and h_L<=2S<=2 sqrt(2X).

For each internal binary true root p=C2^h-1, C=5^w J>=2, let N=ord_p(2)/2<=a, N>=3 odd. Then h<N by p<=2^N+1. Write N=k h+r, 0<=r<h. Since p divides 2^r+C^k, obtain C^k>=C2^h-1-2^(h-1)>=(1/2)C2^h, hence
    (h^2-h)/(N-h)<=log_2 C.
This includes h=1; (h-1)^2<=h^2-h. Disjoint child subtrees yield sum log_2 C <= T+X log_2 5 < T+Y+1. Put U=sum h on R internal binary true roots and B=T+Y+2+h_L, so U=a-B. Cauchy gives
    (U-R)^2 <= (Ra-U)(T+X log_2 5) <= (Ra-U) B.
Cancel B^2 after substitution to get (a-R)^2<=((R+1)a-2R)B. Consequently
    a <= (R+1)B+2R <= (R+1)(B+2).                       (8)
For R=0, a=B exactly. One proper descendant leaf per selected internal root has distinct label, total height <=T and charge <=X (can subtract all true-root charges if desired). From (3), R<=min(T,sqrt T+((9/4)TX)^(1/3)). Thus
    a <= (Y+T+4+2 sqrt(2X)) [1+min(T,sqrt T+((9/4)TX)^(1/3))]. (9)
For T<=c X, a=O_c(X^(5/3)); for T=O(sqrt X), a=O(X^(3/2)); if T=0, exact a<=Y+2+2 sqrt(2X). If T/X->t finite, (5),(8) strengthen to
    a <= [(lambda+t)(gamma t)^(1/3)+o(1)] X^(5/3).
Here no BCZ is needed for binary inequality. This is a root-only residual-height condition, not a bound for arbitrary internal marks with small residual. Prior arbitrary-internal-mark bounds retained.

## 6. Simultaneous two-source leaf allocation
The selected K+R leaves across both colors are DISTINCT by unique ordinary supply. Total selected height <=H+T (even H-K+T), charge <=D+X (even subtract all binary root charges). By (3),
    K+R <= sqrt(H+T)+((9/4)(H+T)(D+X))^(1/3).
Combine (7)'s inherited root factor 4 and (8):
    e/[4(X+D)] + a/[Y+T+4+2 sqrt(2X)]
       <= 2+sqrt(H+T)+((9/4)(H+T)(D+X))^(1/3).          (10)
For X->infinity, D/X->d, T/X->t finite, BCZ removes factor 4 asymptotically and (5) gives the stronger normalized joint estimate
    limsup [ e/((1+d)X^(5/3)) + a/((lambda+t)X^(5/3)) ]
       <= [gamma (lambda+t)(1+d)]^(1/3).
Indeed (K+R)^3<=gamma(H+T)(D+X)+o(X^2), and prior e <= (1+o(1))(K+1)(X+D), (8) bounds a, singleton budgets o(X). This uses a single joint supply budget so cannot separately saturate both colors. No restrictions on relative a,e beyond stated ratios of DESCENDANT transfer/height for asymptotic statement; (7),(9),(10) effective for every solution.

## 7. Verification and limitations
The finite sieve is exact arithmetic only; moment proof treats arbitrary cardinality. No claim that branches are few without descendant control, no absolute X bound, no new actual UPN or official H2 solution. BCZ needed only for five asymptotic coefficient, not effective 5/3 order bounds. D,T can grow freely in present knowledge.

Sources:
- Prior five-root gcd mass and residual inequality: https://github.com/miracleyacchi-lab/open-math-research/tree/55bcdabeaa6943cbf2935bc958f735a286fc382b/Erdos1052/Reports/five-root-gcd-mass-20261216
- Prior arbitrary internal mark orders: local internal_order_budget/PROOF.md.
- Bugeaud-Corvaja-Zannier, Math. Z. 243 (2003), 79-84, https://doi.org/10.1007/s00209-002-0449-z (the previously verified fixed-base theorem).
- Assigned node: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
