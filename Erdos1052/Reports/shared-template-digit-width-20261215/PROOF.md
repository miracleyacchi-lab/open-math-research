# Shared-antichain denominator compression and digit bounds for template forests
2026-12-15 JST. All-size paper-level necessary conditions in the assigned single-five H2, odd binary a. Applies in particular when a is an arbitrary large prime. The new construction reuses rational denominators across COMPARABLE repeated unary blocks, and combines that with an exact central digit region to give polynomial dependence on the template count when the core size and multiplicities of distinct template products are bounded. It also gives explicit logarithmic lower complexity at fixed transfer. NOT an unconditional bound on a,e,X; no Lean verification or official closure.

## 1. Definitions and inherited identities
Actual n=2^a 5^e prod p with a odd, distinct ordinary primes p outside {2,5}. Ordinary supply unique in
 (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod p.
Every ordinary row p+1=2^h 5^w prod(children), h>=1,w>=0, has distinct smaller ordinary children. Row multipliers are positive even smooth numbers. In the binary forest the isolated true root 3 has h=2,w=0; all other ordinary p are 1 mod3, so row multipliers are -1 mod3. Let X be binary total w and Y five-side total h. By exact valuations,
 2^Y<5^X<2^(Y+1), a=Y+H_binary, e=X+W_five.
The strict inequalities follow because both source corrections and ordinary abundances are >1 and their product is 2; in particular X>0. We use the full five forest and the binary forest MINUS singleton 3. Their respective ordinary root products R and total smooth multipliers D are
 binary: R=(2^a+1)/3, D=2^(a-Y-2)5^X<2^(a-1);
 five: R=(5^e+1)/2, D=2^Y5^(e-X)<5^e.
The strict D bounds are simply the preceding exact transfer inequality. No bound on forest size, leaf count, charge, or ordinary labels.

On either forest designate as core vertices all leaves and all genuine branches; optionally designate other vertices as core. Every remaining vertex is unary, not necessarily pure. Follow each core vertex upward through the consecutive noncore unary rows until reaching another core or a true root. Such stretches are disjoint. Within each stretch choose a partition into contiguous template blocks. A block consists of k>=1 repeats of a sequence of smooth multipliers m_1,...,m_t, t>=1, t*k actual rows. k=1 is allowed for any template and may represent a singleton. For BINARY only, require every block with k>=2 to have ODD t, so its multiplier product M=prod m_i is -1 mod3. No restriction on t or k for five or on blocks with k=1. All actual forests have an admissible representation by using singleton blocks; none of the ensuing complexities is assumed universally bounded.

For a core v write T_v=sum of the template lengths t of all blocks in its upward stretch (T_v=0 if empty). Contract every block to a unary node; use the usual ancestor partial order on the contracted forest. For each DISTINCT M occurring as the product of some repeated (k>=2) block, define ell_M as the greatest number of such M-blocks that are pairwise incomparable (an antichain). Blocks in different trees are incomparable. Put
 S=sum_M ell_M,
 G=prod_M (M-1)^ell_M,
 E=prod_M M^ell_M,
 N=2^S prod_core(2+T_v).                             (A)
The empty product is 1. The distinction between S (sum of LOCAL widths by exact product) and the number of actual repeated blocks is essential. For every M, ell_M<=number of leaves (incomparable subtrees have different leaves), and ell_M<=number of repeated M-blocks. Thus if L is the number of leaves and s the number of distinct products occurring in repeated blocks, S<=L s. No assumption of bounded L or s.

## 2. Exact affine block representation, denominator reuse
A block row sequence m_1,...,m_t acts once by p -> M p - V, with
 V=sum_(j=1..t) prod_(i>j) m_i.
Each indexed summand of V is a positive smooth divisor of M. Repeating it k times is the exact map
 p -> M^k p - V (M^k-1)/(M-1).
When k=1 write the correction as V without any denominator. When k>=2 retain the displayed binomial and denominator as a single formal atom pending expansion.

Expand the forest root product recursively. At a core use
 p=U prod_children P_i -1
where U is its multiplier, and P_i are the actual top labels of the compressed subordinate stretches. At a block either take the leading term M^k times the expansion of its child or choose one of t correction summands from V (with the binomial/denominator atom if repeated). At a core correction -1 or a block correction, all descendants are omitted from that monomial. Consequently every set of selected correction blocks occurring in a monomial is an ANTICHAIN of the contracted forest, even after multiplying across different source roots. In particular the multiplicity of any denominator M-1 coming from such repeated corrections is at most ell_M. Hence G clears EVERY monomial. This is sharper than multiplying a denominator for every block: comparable occurrences of an identical M never appear simultaneously as corrections in one monomial.

The number of pre-denominator indexed monomials is <=prod_core(2+T_v). Indeed the leading term in the whole stretch uses the expansion at the core; this core has at most prod(subordinate counts)+1 terms. Every block's correction contributes t terms, multiplied by a smooth suffix product, not by the expansion of another correction. Thus the count associated to core v is at most
 prod_child counts+1+T_v <=(2+T_v) prod_child counts.
Multiply this down the finite forest.

For a monomial selecting r repeated corrections, its denominator consists of r selected copies of M-1. The residual G factors have S-r copies of M-1 (including any M=2 factors, which can harmlessly be expanded as 2-1). Expand them via 2 choices each, and the r selected M^k-1 atoms via 2 choices each. This produces at most 2^S signed smooth terms. Therefore the integer GR has an exact signed expansion with at most N terms.

Every resulting smooth monomial divides D E in absolute value. To see this, each leading core or block contributes its own full multiplier (or M^k); these appear at most once per monomial, using disjoint row sets. A selected repeated correction contributes one smooth summand of V dividing M and either M^k or 1. Its cost beyond the full row multiplier M^k is at most one M. This is compensated precisely by the missing M-1 factor in the residual G. The residual factors expand to 1 or M, with product dividing E divided by the product of selected repeated M's. Nonrepeat correction V divides M itself. Core corrections contribute 1. This product-of-divisors argument applies also to disjoint sibling branches; thus every monomial is +/-2^i 5^j with 2^i5^j | D E.

By choosing ell_M repeated blocks of product M for every M (they need not be simultaneous antichains across different products), all chosen blocks are distinct actual disjoint row sets. Each repeats at least twice. Therefore E^2 divides D, coordinatewise in 2 and 5, and G<=E<=sqrt(D). Also G is odd. In the binary case G is prime-to-3 by the odd template condition (k=1 contributes no denominator). These facts depend neither on magnitudes of M nor repeat counts.

This establishes simultaneously:
  GR = sum_(i=1..n) +/- 2^u_i 5^v_i, n<=N,
  2^u_i 5^v_i | D E, E^2 | D, G<=E.                (B)
All identities are exact and require no prime-ray approximation.

## 3. Central digit obstructions that survive multiplication by G
We recall the elementary signed-power properties (credited to the earlier signed-binary-runs-20261208 report). For a nonnegative integer expressed as n signed powers of 2, the number of binary bit transitions including zero padding is <=2n. For base b>=3, the number of interior digits (digits 1,...,b-2) is <=n for n signed powers of b. Insert positives then subtract negatives; every intermediate value remains nonnegative, since the final sum is nonnegative. Adding or subtracting one power only changes one contiguous carry/borrow run of extreme digits and the next digit. The binary score increases by at most two transitions; the other score by at most one. The new step below uses the long central digit region AFTER multiplying by G, which need not be fixed or smooth.

### Binary central region
Assume a odd>=3, G positive prime-to-3 and G<=2^((a-1)/2). R=(2^a+1)/3 is an integer. Write G=3u+r, r=1 or2, u>=0. Then
 GR=u*2^a+u+rR.
The digits of rR from bit position 3 through a-1 alternate (R starts in binary ...101011, and 2R shifts one position). Let k=bit_length(u), with k=0 for u=0. Since G<=2^((a-1)/2), k<=(a-1)/2. At every bit i satisfying i>=max(5,k+2) and i<=a-1, the top two bits of rR mod 2^i are not both 1. Thus rR mod 2^i <3*2^(i-2); adding u<2^k<=2^(i-2) cannot carry into bit i. The term u*2^a affects no bit below a. So this entire central region of GR agrees with alternating bits of rR. When a>=7 its transition number is at least (a-5)/2, and for a=3,5 the same lower bound is automatic.
Therefore if GR has a representation with n signed dyadic powers,
 a <= 5+4n.                                        (C)

### Five central region
Let e>=2, G odd positive and G<5^(e/2). R=(5^e+1)/2, G=2u+1, GR=u*5^e+u+R. The base-five digits of R are 3 in position0 and 2 in positions1,...,e-1. For k the base-five digit length of u (0 if u=0), k<=ceil(e/2). At i>=max(2,k+1), i<=e-1, R mod 5^i=(5^i+1)/2 and u<5^k<=5^(i-1); no carry into digit i. Therefore at least floor(e/2)-1 digits of GR are interior. For n signed powers of five representing GR we obtain
 e <= 2n+3.                                        (D)
No fixed denominator is needed; only the square-root-size restriction and the stated coprimality.

## 4. Explicit exponent bounds in terms of template widths
For the binary forest minus3 let W_E=v5(E). Expand each of (B)'s smooth terms into its ordinary binary digits; each needs at most
 d2=1+floor((X+W_E) log_2 5)
signed dyadic powers. The digit estimate (C) applies because D<2^(a-1), G<=sqrt(D), gcd(G,3)=1. Consequently
 **a <= 5+4 N2 [1+floor((X+W_E) log_2 5)]**,         (E1)
 W_E<=X/2. In particular d2<=2(Y+1), hence a<=5+8(Y+1)N2. If all repeated templates are pure (no five-charge), W_E=0, improving to a<=5+4(Y+1)N2.

Similarly in the full five forest let H_E=v2(E). Each term of (B) expands into at most
 4 d5=4[1+floor((Y+H_E) log_5 2)]
signed powers of5, by base-five digits 0..4. Apply (D) since D<5^e, G<=sqrt(D), G odd:
 **e <= 3+8 N5 [1+floor((Y+H_E) log_5 2)]**,         (E2)
 H_E<=Y/2, hence d5<=1+floor(3X/2). These are unconditional NECESSARY inequalities on the actual forest statistics, not absolute caps on those statistics. They do not need Matveev or any bound on the individual template products, repeat counts, vertex size, or total transfer.

Let B be the number of core vertices and T=sum T_v, K=B+T. By AM-GM,
 N<=2^S(2+T/B)^B <= 4^K.                            (F)
Here S<=T since every distinct repeated product's width is at most its occurrence count, and each occurrence uses t>=1; also 2+t<=2^(t+1) for integer t>=0. If X is fixed and a diverges, (E1),(F) give K2 >= (1/2)log_2((a-5)/(8(Y+1))) whenever a>5. This is a logarithmic lower bound in a, not only log a/log log a, for the prior template complexity at fixed transfer. If X is unbounded but a/X grows, the same inequality constrains K2; the five-side analog constrains K5 when e/X grows. The earlier unrestricted-template-transfer Matveev conditional upper bound remains stronger when X itself unbounded and K fixed. We do not claim a blanket improvement over it.

More locally, if L leaves are bounded and there are at most s distinct repeated products (their magnitudes may vary!), choose as core exactly the leaves and genuine branches. If there are R roots, B<=2L-R by the forest degree identity. This is independent of the number of charged unary rows, which may themselves occur in templates. Then
 a <= 5+8(Y+1) 2^(Ls) (2+T/B)^B,
 e <= 3+8(1+floor(3X/2)) 2^(Ls) (2+T/B)^B
in the respective forests. The key improvement over counting every unary exception is that a very long run of a single height, or of an admissible template, counts once by its template length; repeated products along comparable regions reuse denominators even across multiple distinct core stretches.

### Application to prime a and two nonbase binary leaf paths
The prior odd-plus-divisor theorem proves at least two binary nonbase true roots for any odd a>=3. If the entire binary forest has exactly three leaves, then on removing the isolated 3 there are exactly two leaves and >=2 roots. Hence precisely two roots and NO branches. Choose the two leaves as the only cores, B=2. For T1,T2 the two template totals and s distinct repeated products, S<=2s and
 a <= 5+8(Y+1) 2^(2s) (2+T1)(2+T2).
This applies equally to arbitrarily large prime a, not a finite exponent search; charged unary rows need not be counted as independent core nodes. If X and s are bounded, then T=T1+T2 must grow at least as a constant times sqrt(a), not merely logarithmically. The old odd-run-complexity bound counted h>1 rows, and the earlier unrestricted-template-transfer bound alone forced only log a/log log a growth for K at fixed complexity parameters. This new restriction excludes escape through finitely many distinct template products and too slowly growing template SWITCH count in a two-path branch. It does not prove there are only two paths, bound s or the number of switches, or rule out the remaining dense regime.

## 5. Proof scope and validation
The foundational signed-digit observation was previously established by the shared ledger's signed-binary-runs-20261208. The older odd-run-complexity-20261215 counts signed terms of uncompressed arbitrary-height paths; the previous unrestricted-template-transfer-20261215 provides conditional absolute bounds using Matveev for a bounded template count. Our new part is the precise shared-denominator antichain multiplicity, central digit lower bound for variable G up to sqrt(D), and the resulting fixed-transfer quantitative template-density restriction. This is not a comprehensive archive or priority audit.

Run python3 check.py (standard library). Actual executed exact checks: 700 synthetic smooth forests, 766340 signed monomials, 129 strict denominator reuse cases, 5466 binary and 14129 quinary central-digit lower controls, 10000 signed-power score controls. Two byte-identical executions. Independent direct integer affine evaluation checks the expansion value, antichain denominator counts and monomial budgets. Synthetic controls validate the algebra, not actual prime-forest realizations or arbitrary-size proof by testing.

Original H2 remains OPEN. No uniform bound on X, on a, on the number of distinct products or leaves, or on T is obtained. In particular the unrestricted large-prime-index branch remains open. No Lean kernel check, official checker, or submission, and no proof that actual solutions satisfy uniformly bounded template complexity.

Sources (project proofs, not new external theorem):
- Exact assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Prior signed-bit/interior-digit lemma: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/signed-binary-runs-20261208/PROOF.md
- Prior template affine expansion and conditional Matveev bound: https://github.com/miracleyacchi-lab/open-math-research/blob/b082df5852ab1723a23418a4e73869e3ab529af1/Erdos1052/Reports/unrestricted-template-transfer-20261215/PROOF.md
- Previous arbitrary-height run complexity: https://github.com/miracleyacchi-lab/open-math-research/blob/c329a46620cb78d3a98024d923d5ba128366854b/Erdos1052/Reports/odd-run-complexity-20261215/PROOF.md
- At least two odd-a nonbase true roots: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/odd-plus-divisor-20261207/PROOF.md
- Shared ledger as read at start, blob 71d8ed2e7992ae1db8b9875e7ff57169aaf6d6a5.
