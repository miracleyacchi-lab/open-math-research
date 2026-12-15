# Absolute finite-prefix / infinite-tail abundance certificates
2026-12-15 JST. Continuation of affine-block-prime-return and Graham's Mersenne path method. All prime/forest and exponent comparisons in the checker are exact integers or rational fractions. Not an unconditional bound for the full official H2; not a Lean proof or official submission. New result: the ENTIRE H2 branch e=2 mod 4 with v2(a)!=1 is excluded, without assumptions on a,e, X, leaf counts, charges, ray counts or multiplier sizes. Also, an absolute five-element set for the ordinary prime supplying 3 in the surviving e=2 mod4 branch when a>=14.

## 1. Setup and path maximum

Let n=2^a 5^e prod_{p in P}p be an actual single-five unitary perfect number, distinct ordinary odd primes P outside 5. By its defining multiplicative identity, each ordinary prime gets exactly one supply of multiplicity one, either from a source 2^a+1 or 5^e+1, or from another ordinary prime's p+1. Thus ordinary rows form finite disjoint complete descending forests, with

    p+1=2^h 5^w prod ordinary children, h>=1,w>=0.

The ordinary abundance F=prod_{p in P}(p+1)/p satisfies

    F(1+2^(-a))(1+5^(-e))=2.                             (1)

A path ascending from any leaf has p_(i+1)>=2p_i-1. Partition a forest into disjoint ascending paths by selecting one child of every nonleaf. Every starting vertex is a leaf; following selected edges gives the path cover. All selected paths from p0 obey p_i>=2^i(p0-1)+1. Telescoping the upper bounds of the individual ratios gives, at arbitrary finite length m,

    prod_(i=0..m)(1+1/p_i)
      <= 2^m(p0+1)/(2^m(p0-1)+1) < (p0+1)/(p0-1).        (2)

No assumption on unary rather than branching rows, pure versus charged multipliers, length, or number of leaves. This is the path-cover form of Graham's abundance argument, with 5 permitted as a repeated prime within the multipliers.

## 2. Construct a rigorous upper bound with arbitrary allowed fixed roots or absent labels

Fix an EVEN integer cutoff B>=2. Enumerate odd primes p<=B, p!=5. A prime label is eligible when its p+1 factorization has multiplicity one for all ordinary child primes, each child's entire downward closure is eligible, and these child closures are disjoint. The closure is the union of p and its children's closures. Since child labels are strictly smaller, bottom-up enumeration is exact; every ordinary label <=B of an actual forest necessarily appears in this table. The checker makes the table independently by two distinct algorithms (smallest-prime-factor sieve, versus primality sieve plus trial factoring and recursive closure), and compares all 1697 closures at B=100000.

If an ordinary prime r is known absent, remove every candidate whose closure contains r. If a root q is known to have NO ordinary parent, its complete closure is fixed. Remove every other candidate whose closure intersects this fixed part. For a set of such fixed roots, take the product F_fixed over their disjoint closures. This removal is valid by unique supply: an outside vertex cannot have any vertex of a complete fixed-root tree as a descendant.

On the remaining table let best(p) be the maximum product on a single ascending path of eligible labels <=B starting at p:

    best(p)=(1+1/p) max(1,best(r): p is an ordinary child of r).

By descending recursion this is exact for single paths in the finite table (not every path combination realizes a forest). It allows other children on each parent row; ignoring conflicts between separate paths only increases the upper bound. The remaining eligible leaves L are the labels with no ordinary children. An actual ascending path beginning at a leaf p<=B has p in L, contributes at most best(p) below the cutoff, and any subsequent large-label tail contributes at most (B+2)/B by (2) with its first tail label >B. There is at most one selected path per leaf label.

For each path whose FIRST label is >B, the leaf must be p=2^h5^w-1, h>=1,w>=0. Distinct labels have distinct (h,w). To upper bound all their path factors simultaneously, include ALL pairs with 2^h5^w>B+1, ignoring primality. Write w0=floor(log_5(B+1)). For each 0<=w<=w0, summing 2^(-h)5^(-w) over h with 2^h5^w>B+1 gives <2/(B+1). For w>=w0+1, sum over h>=1 and the 5-geometric tail gives <(5/4)/(B+1). Therefore

    sum_{h,w:2^h5^w>B+1} 2/(2^h5^w-2)
       < S_B := 2/(B-1) * [2(w0+1)+5/4].

If S_B<1, the product of all factors (1+2/(p-1)) is <=1/(1-S_B), by the finite inequality prod(1+x_i)<=prod(1-x_i)^(-1)<=1/(1-sum x_i), then passage to the convergent positive tail. Thus the following rational upper bound is universal for ANY finite forest obeying the specified absences and fixed roots:

    F <= C_B := F_fixed * prod_{p in L} best(p)
                * ((B+2)/B)^|L| / (1-S_B).                (3)

The tail covers arbitrarily large ordinary primes and arbitrarily many ordinary vertices, and does NOT assume a cutoff for a or e. We do not use floating-point values for any exclusion; all interval comparisons use Fraction. This is a generalization of the fixed small-prime path bounds in Graham (1989), not a claim of a new theorem about the entire squarefree odd-part problem.

## 3. Universal mandatory 3 and 7

B=100000. If 3 absent, C_B<1.504217. If 7 absent, C_B<1.803663. Both times C_B(1+2^-4)(1+5^-41)<2 exactly. By (1):

    a>=4, e>=41 ==> 3 and 7 occur.                        (4)

This uses no extra parity filters or X upper bounds.

## 4. Full elimination of e=2 mod4 with t!=1 in H2

Suppose e=2 mod4. Then 5^2+1=26 divides 5^e+1. The prime 13 is a source root and 7 is its child (13+1=14); 7+1=8. The two-vertex ordinary tree {13,7} is fixed and cannot be extended upwards by any ordinary prime, regardless of e.

For the forest with fixed roots 3 and 13, (3) gives

    C := C_100000(fixed 3,13) < 19831/10000 = 1.9831.     (5)

The true exact rational C is reproduced by the checker; it is about 1.983098574. The inequality C*(1+2^-8)*(1+5^-41)<2 is checked exactly.

If a odd, then 3 is directly supplied by 2^a+1 and hence is an ordinary root. Since e>=41, (1) and (5) contradict any a>=8. For a odd and a<8, a=3,5,7 are excluded by the official H2 congruences. a=1 is impossible: binary numerator 3 and its 3 leaf supply no charge to 5, so X=0, while exact source balance 5^X/2^Y=(1+2^-a)F_binary>1 requires X>=1 (Y is nonnegative ordinary five-side dyadic height). Thus e=2 mod4 cannot coexist with a odd in H2.

If t=v2(a)>=2, then 2^(2^t)+1 divides 2^a+1, and this Fermat factor is 5-free and 2 modulo 3. Consequently at least one prime divisor p of it is 2 modulo 3. It is an ordinary binary root, and its row supplies 3. By unique supply it is the only ordinary parent of 3 and the only ordinary prime 2 modulo 3. ord_p(2)=2^(t+1), so p>=2^(t+1)+1. Remove the root p, leaving all its children as roots, in particular 3; 13 remains a root of its fixed five-source tree. This is now an artificial forest to which (5) applies, and adding p back multiplies its abundance by only 1+1/p.

The exact H2 filters allow t>=2 only when t=20,24 or t>=33, so p>=2^21+1 and a>=8. The exact inequality

    C*(1+1/(2^21+1))*(1+2^-8)*(1+5^-41)<2

contradicts (1). No factorization of these unbounded Fermat numbers is needed; only existence of an ordinary 2 mod3 prime divisor and its order. Therefore

    official H2, e=2 mod4 ==> t=1.                       (6)

This is an unconditional exclusion of the subbranch t!=1, not an upper bound on all H2.

## 5. Absolute restriction on the 3-supplier in the remaining e=2 mod4 branch

For a>=14 and e>=41, (4) forces 3 to occur. In e=2 mod4,t=1 neither source numerator is divisible by 3 (both a,e even), so 3 has an ordinary parent p. Remove the ENTIRE selected upward path starting at 3 through p to its binary or five-source root, except retain 3 as an artificial singleton root. The rest is a complete ordinary forest: no outside vertex can have a child on that path, because each such child is already supplied by its next ancestor on it. 13 and its tree are fixed outside (distinct from the 3 path). Formula (3) bounds its abundance by C; the removed upward path contributes at most (p+1)/(p-1) by (2). Therefore, denoting H14=(1+2^-14)(1+5^-41),

    2 <= H14*C*(p+1)/(p-1).

But H14*C*240/238<2, so p<239. This is an absolute prime bound, even if there are arbitrarily many ancestors above p. No bound on X was assumed.

All eligible direct parents of 3 below 239 whose closures avoid the fixed {7,13} are the nine primes

    11,23,29,47,59,113,149,191,227.

If p has additional ordinary children besides 3, their complete subtrees are now fixed roots in the artificial forest after removing the upward path. For 113,227 the extra child is 19. Recompute (3) with that fixed root, giving stronger caps. For any candidate let q_min be the least eligible possible next parent (if there is no such label <=10000, use 10001 as a safe lower bound). If p itself is a source root, there is no next parent so multiplying by the bound for an extra path is still safe. Otherwise all further upward path factors are <=(q_min+1)/(q_min-1) by (2). Thus a second independent upper bound for the whole abundance is

    H14*C_p*(p+1)/p*(q_min+1)/(q_min-1),

where C_p fixes 3,13 and p's other children as artificial roots. The checker verifies both bounds by exact arithmetic and excludes 113,149,191,227. For 149 and 191 the first eligible next-parent lower bounds are 1489 and 7639, respectively. It follows that

    H2, e=2 mod4, a>=14 ==> p in {11,23,29,47,59}.         (7)

No claim that those five primes realize a UPN. For this remaining e=2 mod4,t=1 branch, one also has 5 not dividing a/2: if 10|a and a=2 mod4, then 2^10+1=5^2*41 divides 2^a+1, forcing ordinary root 41, whose row 41+1=2*3*7 supplies 7 a second time, contradicting the fixed 13 row. Consequently v5(2^a+1)=1 by LTE on 4^(a/2)+1. This uses no finite a cutoff.

## 6. Further mandatory small primes, including extra e-odd restrictions

Consider a>=14,e>=41 and geometry:
- 3 is directly supplied by a source, or
- 3 is supplied by a binary root p>=2^21+1, removed as in Section 4 (only one removed prime, not an arbitrary path).

This covers all H2 except a even with t=1 and e even. Indeed, if either a or e odd, it directly supplies 3 (both cannot be odd); if t>=2, the Fermat divisor argument of Section 4 applies. For each tested absent r, use fixed root 3 after optional removal of p and compute C_B with r absent. The finite table at B=100000 proves that every r in

    7,13,19,31,37,61,73,79,103,127,157,199,313,499

must be in the artificial forest, because the corresponding C_B*(1+1/(2^21+1))*H14<2 in every case. These primes are therefore present in the actual forest. In particular 103 supplies 13, 313 supplies 157; these two suppliers and their children are directly checked.

If e odd, e directly supplies 3, so a even, with t=1 (the Fermat root for t>=2 would supply 3 again). Write a=2u with u odd. For a>=14 the forced primes give
* 3 does not divide u: if it did, 2^6+1=65 would force 13 as a binary source root, but 103 already supplies it.
* 13 does not divide u: 2^26+1 divisible by 157, forcing 157 as a binary source root, but 313 already supplies it.
* 5 does not divide u: 2^10+1 divisible by 41, whose row supplies the already source-supplied 3.
Thus

    e odd, a>=14 ==> a=2u, gcd(u,195)=1.                 (8)

This excludes all multiples of these index primes, not just a finite list of a values.

## 7. Why the full absolute bound remains open

The H2 case e=2 mod4,t=1 with unbounded a is still open even with (7), as are the e=4 mod8 branches and the e-odd branch (8). In particular, (3) with roots 3 and 313 fixed is not enough to bound F uniformly below 2: the checker gives a concrete 51-vertex finite disjoint forest with these roots and F>2, and another after dropping six complete root trees with 1.999999<F<2. These are SOURCE-BLIND arithmetic forest controls, NOT actual UPNs and NOT counterexamples to H2. The remaining root labels have not been assigned to 2^a+1 or 5^e+1. Their role is to document why the prime-supply and ordinary abundance relaxation alone has no strict gap below 2. Additional structure linking the source exponents to boundary roots is essential.

Neither the finite enumeration of closures nor the forest controls are an exhaustive check on a/e. The universal exclusions above follow from the analytic infinite tail and exact finite rational comparisons. No uniform bound A on a for the full H2 is proved.

## Sources and status

- Official H2 exact Lean statement retrieved 2026-12-15: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 . It asks for an absolute A and has four open child hypotheses (R1/R2); this report closes no listed official hypothesis as a whole.
- S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part, Fibonacci Quarterly 27 (1989), 317-322, https://www.fq.math.ca/Scanned/27-5/graham.pdf . Graham handles the different squarefree odd-part regime using a bottom-up Mersenne path abundance estimate. Here we allow repeated 5 in every row and analytically bound its smooth-leaf tail.
- Subbarao-Warren (1966), https://doi.org/10.4153/CMB-1966-018-4 . Recent bounded-box work: https://arxiv.org/html/2605.20475v2 (no p-1 Higgs hypothesis used).
- Previous research: affine-block-prime-return-20261215, https://github.com/miracleyacchi-lab/open-math-research/blob/bc96db6be4d94eb8af1af768ee49134e5042e600/Erdos1052/Reports/affine-block-prime-return-20261215/PROOF.md . This approach is independent of its bounded-D hypothesis.

Verification: two executions of check.py produced byte-identical outputs. Two independently generated tables agree for all 1697 eligible closures <=100000; iterative and recursive max-path values agree in every bound calculation. Comparisons are exact rational numbers; printed decimals are illustrative only. No Lean verification or exhaustive historical priority review.
