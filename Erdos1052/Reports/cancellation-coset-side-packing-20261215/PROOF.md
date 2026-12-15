# Nonprimitive auxiliary cosets and side-tree packing in exceptional cancellation
2026-12-15 JST. Exact single-five odd-a assigned H2, only the exceptional pure binary repeat exact cancellation, as in the preceding immutable report. No absolute upper bound on X, a or e; no proof of all cancellation cases.

## 1. Prior setup, and canonical runs in k periods
a=ell^alpha, alpha>=2, ell odd prime, s=a/ell, ell>10^40638 from the prior auxiliary-prime bootstrap. S=2^s+1; G=S*5^{W_A}J_A with J_A the product of all immediate side child primes along the strict ancestor path of the selected repeated block. All ordinary labels other than protected 3 are 1 mod3, distinct; all side labels are outside the marked block, pairwise incomparable, and their complete subtrees are disjoint. The five-source tree rooted at 313 includes 157 and 79 (e=4 mod8 in this stratum, prior odd-transfer-coloring). Thus 79,157,313 cannot be in these binary side subtrees. G is squarefree outside 5, pairwise coprime components. T=ord_G(2), T|t (the word height), k>=2 and kT<=kt<a=ell*s; 12*s*5^{W_A}|T. The actual phases j in [0,kt] have residue D_j=-2^{L+j} mod G in [1,G-1]; odd residues correspond exactly to actual distinct ordinary prime labels y_j=(2^{L+j}+D_j)/G. All actual block labels =1 mod5 and =1 mod3. No literal assumption on the size, depth, charge, or number of side subtrees.

The cyclic unit-height arc D=G-2^i, 1<=i<=floor(log2 G), has at least s+1 unit edges. In fact G>=7S, so floor(log2 G)>=s+2. Choose a nonwrapping subarc with at least ceil((s+1)/2) edges in [0,T]. Translate this arc by jT, j=0,...,k-1, to get k actual homologous runs in [0,kT]. On each run, the actual labels have form
 y_{i,m}=1+2^i C_m, C_m=(2^{mT}-1)/G
where i ranges consecutively over the selected arc and m ranges over k consecutive integers (each shift raises m by 1). Indeed L+j-i=mT, with 1<=i<T since G|2^T-1, and L>=1 implies m>=0. m=0 would make all these labels 1, so actual runs have m>=1. Put C=C_1. For any prime p|G, binomial expansion of (1+GC)^m gives C_m=m C (mod p). This is exact for arbitrary m, including moving ancestor factors.

## 2. Coset gap lemma, independent of primitivity
For an odd prime p put H=<2> in F_p^*, d=ord_p(2), and let Gamma(p) be the maximum, over all multiplicative cosets of H, of their largest cyclic gap on {0,...,p-1} (gap measured between consecutive elements, with wraparound). Then
 Gamma(p)<=min(p-d+1,(p+1)/2).
Indeed the first bound follows from cardinality d. If a coset has largest gap g>p/2, all its elements lie on the complementary closed arc of length p-g<p/2. Doubling maps that arc monotonically in cyclic order to an arc of length 2(p-g)<p. As doubling permutes the coset, it therefore induces a cyclic-order-preserving permutation of its vertices and gaps. Every gap except the unique g doubles; the gap g maps to 2g-p. Following the induced permutation of gaps starting at g until it returns after n steps gives
 g=2^{n-1}(2g-p), so g/p=2^{n-1}/(2^n-1).
Here n>=2 (the first image is strictly smaller). Coprimality of numerator and denominator implies 2^n-1|p. Since p is prime, p=2^n-1 and g=(p+1)/2. In particular if p is not a Mersenne prime then Gamma(p)<=(p-1)/2. If 2 is primitive modulo p, Gamma(p)=2. These statements hold for every odd prime, without a prime distribution theorem.

For any p|G (p is forbidden as a label in the actual block), suppose d<=ceil((s+1)/2) and p does not divide C. Each selected unit run has at least d consecutive indices i, hence covers all H in its powers of 2. If m belongs to the coset -C^{-1}H, then a label y_{i,m} is divisible by p, impossible. The k consecutive m must avoid a complete residue coset, giving
                       k <= Gamma(p)-1
                           <= min(p-d,(p-1)/2).
For a non-Mersenne p the last bound improves to (p-3)/2. Equivalently k>=Gamma(p) forces p|C. No primitive-root hypothesis. For any p|G appearing to exact exponent 1 (all ordinary side labels), with d=ord_p(2), LTE gives
 v_p(C)=v_p(2^d-1)+v_p(T)-1.
Thus if p is non-Wieferich to base2 (2^(p-1) !=1 mod p^2), v_p(2^d-1)=1, and k>=Gamma(p) forces p|T. This is a necessary period condition, not an assertion of prime occurrence.

## 3. Increasing side order witnesses and maximum side prime
If p|J_A, p!=ell, p non-Wieferich, d passes the run threshold and k>=Gamma(p), then p|T. By the exact lcm decomposition
 T=lcm(2s, ord_{5^{W_A}}2, {ord_r2:r|J_A})
(interpret the order at 5^0 as 1), this p cannot be supplied by S or the 5-component. It requires a distinct side prime r with p|ord_r2|r-1. Since r=1 mod3, odd, and p>=7, r>=6p+1. Such witness steps are strictly increasing and hence terminate in the finite side set.

In particular let R=max prime divisor of J_A (nonempty from prior 3-order witness). Unless R=ell, R does not divide T: all side orders are <=R-1, and neither S nor 5-component supplies R>=7. If R is non-Wieferich and ord_R(2)<=ceil((s+1)/2), then
 k<=Gamma(R)-1<=(R-1)/2.
The run threshold is automatic if R<=2k, since s>=ell>12k. Moreover R=ell implies R>12k. Consequently, in ALL exceptional cancellations:
                 R>=2k+1 OR R is base-2 Wieferich.
If R is non-Mersenne and non-Wieferich and the run threshold holds, R>=2k+3. A non-Wieferich largest side prime R with 2 primitive modulo it and R!=ell cannot satisfy the run threshold at all (k>=2 contradicts Gamma(R)=2). These eliminate further structural subfamilies even at arbitrary ell, not all exact cancellations.

## 4. Nonprimitive auxiliaries outside G
Let p be an odd prime with H=<2> of index 2 and d=|H| odd. Suppose d<=ceil((s+1)/2), p not dividing G, and B=<2^T> nontrivial. For any b in B other than 1, the two nonzero elements 1-b and 1-b^{-1} differ by the multiplicative factor -b^{-1}, which is outside H because d is odd (H has odd order); thus 1-B intersects both cosets of H. For p outside G, condition p|y_{i,m} is equivalent to (1-(2^T)^m) belonging to GH, with i covering one d-step interval. If k>=ord_p(2^T), the k consecutive m cover B, so at least one label is divisible by p. If p is forbidden (p not 1 mod3 or not 1 mod5), contradiction; if p is allowed and k>=2 ord_p(2^T), obtain two distinct divisible labels, also contradiction. Accordingly d|T if k>=d for forbidden p, or k>=2d for arbitrary p, assuming run threshold. If p|G then d|T already, so the implication is general. This does not presume infinitude of index-two primes. For example every safe prime p=2d+1>7 with d prime and p=7 mod8 has d odd, ord_p2=d (by the elementary quadratic-residue criterion for 2), and p=2 mod3, forbidden. Thus every such d<=k divides T; this is all-size and does not require that 2 be primitive. The more general exact threshold is ord_p(2^T), not d. The certificate does not use Artin or GRH.

## 5. Simultaneous side order mass and distinct-leaf packing
Use the preceding exact finite auxiliary sieve at N=10^6. Let B=B_N, and B*=B divided by its full 2- and 5-primary parts. B* odd, 40633 decimal digits, bit length 134980. All prime divisors of B are <ell, and B|T. Thus
 B* | lcm_{r|J_A} (odd part of ord_r2).
Writing m for #distinct side child primes, each odd part <=(r-1)/2, so
 B* <= prod_{r|J_A} (r-1)/2 < J_A/2^m.
This bound is paid by the actual strict ancestor side subforest, NOT by other roots, the ancestors' own powers of 2/5, or descendants of marked block. In particular log2 J_A>134979+m. Every prime power q^v||B* with q!=3 has a side witness r>=6q^v+1. Largest such q^v in the finite arithmetic certificate is 499781, from primitive auxiliary 999563; a corresponding side prime must be >=2998687. This is forced for every cancellation, no cutoff on a or side sizes.

Stronger: remove also the entire 3-primary part of B to obtain Bcirc, with 40629 decimal digits and bit length 134967. Because r is odd and 1 mod3, the prime-to-(2,3,5) part of its order divides (r-1)/6. Consequently
 Bcirc | lcm_{r|J_A} ((r-1)/6),
 Bcirc <= prod_{r|J_A} ((r-1)/6) < J_A/6^m.
Consider proposed upper cap R<=2^b. Each of the m disjoint side subtrees contains at least one distinct ordinary prime leaf p=2^h5^w-1<=R. Here h>=1,w>=0, h+w odd from modulo3, p>=7, p cannot be protected 79,157,313. If w>0 then gcd(h,w)=1 (otherwise 2^h5^w-1 factors nontrivially); if w=0 then h is prime (Mersenne factorization). Let L_b be the number of pairs (h,w) in this range satisfying these necessary constraints, not divisible by any prime 7<=p0<1000 except when p equals that divisor, and passing the seven fixed strong probable-prime tests to bases 2,3,5,7,11,13,17. A strong probable-prime test is here used ONLY as a deterministic NECESSARY test for primality: a failure proves compositeness, but a passing large number is not asserted prime. Hence L_b is a rigorous upper count of possible prime leaves of arbitrary size. No statistical inference or unverified primality assumption.
Then
   m<=L_b, Bcirc<(2^b/6)^m<=(2^b/6)^{L_b}.
For b=326, L_b=415 (exact upper count), and the exact integer comparison
                     Bcirc*6^415 >= 2^(326*415)
gives impossibility. Accordingly
                            R>2^326.
The independent implementation with SymPy strong tests and reversed h/w traversal agrees on the entire list of 415 survivors; all primality tests of large survivors are unnecessary. Tested cap 2^327 is not excluded by this particular capacity inequality. This is a joint disjoint-tree obstruction to using any number of moderately sized side primes to supply the period; no finite enumeration of a, marked chains, or arbitrary side trees.
Equivalently for any b with R<=2^b one needs m>log(Bcirc)/log(2^b/6). At most X side leaves can have w>0, and uncharged leaves have prime h<=b, so m<=X+pi(b); therefore the necessary conditional lower bound
 X>log(Bcirc)/log(2^b/6)-pi(b).
This is not an absolute bound on transfer. With moving R there is no upper bound on m or X supplied here.

## 6. Sources, verification, remaining scope
- Previous exact period and primitive auxiliary proof: https://github.com/miracleyacchi-lab/open-math-research/blob/f338916be19c5ae98a37151c3cb868f5ed3e74dc/Erdos1052/Reports/cancellation-period-auxiliary-20261215/PROOF.md
- Exact cancellation classification: https://github.com/miracleyacchi-lab/open-math-research/blob/8913f88db8c8850eb11d2969cac2aef10555689d/Erdos1052/Reports/incomparable-repeat-cancellation-20261215/PROOF.md
- Protected 313 chain and odd setup: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Related prior phase drift: https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/phase-return-gaps-20261208 (bounds phase return by p cycles; increment here gap of arbitrary doubling subgroup and specific side-order witnesses).
- Related prior full orbit/halfturn and ordinary leaf packing: https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/halfturn-shadow-20261213 and https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/cyclotomic-block-cancellation-20261215. Targeted overlap review only, no priority claim.
Finite exact control logs test coset gaps, index-two pairs, canonical drift, prior sieve digest, and leaf enumeration. None is an actual H2 solution. Universal implications above are algebraic. Remaining exact-cancellation class can have very large side primes, nonprimitive auxiliary drift avoiding cosets, Wieferich or other prime-power period suppliers, and unbounded side trees. Moreover arbitrary H2 need not have any exact cancellation repeat, so even exclusion of this regime alone would not prove the full H2 or absolute X/a/e. No Lean/kernel/official submission.
