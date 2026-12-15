# Source-packet collision and a full 100-smooth odd-part exclusion
2026-12-15 JST. Paper-level proof with exact integer/rational Python certificate, no Lean verification or complete H2 solution claimed.

## 1. The theorem and scope

For the official assigned H2 of Erdős 1052, write a=v2(n), e=v5(n), a=2^t u with u odd. We prove:

* If t=0, every prime divisor of a exceeds 100.
* If t=1, every prime divisor of u other than 3 exceeds 100, and 27 does not divide u.
* In either t=0 or t=1, u MUST have some prime divisor exceeding 100. Equivalently the entire 100-smooth odd-part subfamily in these two dyadic strata is impossible. Before closing the residual small exponents, the absolute bound in that subfamily is a<=18.
* If e is odd, every prime divisor of e exceeds 61.
* If t=1, e odd or e=2 mod 4, and a>=14, even 3 does not divide u.

There is no cutoff on a, e, their prime exponents, ordinary vertex counts, root sizes, or forest heights. These are new reductions of the escape space, not an absolute bound on unrestricted official H2.

## 2. Setting and collisions

Under H2, n=2^a 5^e prod P, P distinct odd primes outside 5; e>=41 and 8 does not divide e. If a=0, the equation of unitary perfection forces v2 of the LHS to be 1; every odd prime power contributes at least one, so only 5^e can occur, which cannot be perfect. Thus a>=1. The defining identity is

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_(p in P)p.

Every ordinary prime gets a unique supplier of multiplicity one. Every ordinary root supplied by a source must have a complete descendant tree, with ordinary children the ordinary prime factors of p+1. Children decrease strictly. Repetition anywhere, or overlapping complete trees from distinct true roots, is impossible.

For base B0 in {2,5}, let b be a power of 2 and suppose its source exponent E=b*v with v odd. If an odd d divides v, B0^(bd)+1 divides B0^E+1. Every ordinary prime p with B0^(bd)=-1 mod p is a compulsory true root. We do NOT need to factor the entire source numerator or the entire cyclotomic packet. The certificate checks each such congruence directly.

## 3. Odd source exponents

For either B0=2 or 5, B0=-1 mod3. Odd E supplies 3 directly. If q is a prime divisor of E, (B0^q+1)/(B0+1) is congruent to q mod3, by its alternating geometric sum evaluated at -1. If q=3 it supplies a further factor 3. If q=2 mod3, this quotient is odd, 5-free (for base 2, the power exponent is odd; for base 5 this is immediate), and 2 mod3. Hence it has an ordinary prime divisor p=2 mod3, whose row supplies the directly supplied 3 for a second time. So EVERY prime divisor q of an odd source exponent is 1 mod3, independent of its size. (This is stronger than merely imposing E=1 mod6.)

For odd a the remaining primes q<=100 are covered by the following compulsory binary root-to-3 paths. Each consecutive label divides its predecessor plus 1.

| q | path |
|---|---|
| 7 | 43,11,3 |
| 13 | 2731,683,3 |
| 19 | 174763,43691,3 |
| 31 | 715827883,59,3 |
| 37 | 25781083,920753,3 |
| 43 | 2932031007403,83,3 |
| 61 | 768614336404564651,2833,109,11,3 |
| 67 | 7327657,281833,41,3 |
| 73 | 1753,877,439,11,3 |
| 79 | 201487636602438195784363,43,11,3 |
| 97 | 971,3 |

Each label is certified prime; for the three largest roots the checker uses a complete factorization of p-1 and a Lucas order certificate, with elementary trial division for the smaller factors. Each root obeys 2^q=-1 mod p. The last label 3 cannot occur in these trees because it already has a direct source supply. This excludes ALL those q, regardless of a/q. For a=1 the binary source supplies 3, and 3+1=4 and the even 5^e+1 already contribute at least 3 dyadic units, exceeding a+1=2. Thus a odd with 100-smooth prime support is impossible.

For odd e, the same reasoning covers q=3 or q=2 mod3, and the remaining q<=61 have compulsory five-source roots (q,p)=(7,29),(13,5227),(19,761),(31,1303),(37,9103),(43,9547),(61,367). Each either has an intrinsically invalid ordinary closure or contains 3. The independently computed complete closure table described below verifies this. Thus all prime divisors of odd e exceed 61.

## 4. Even binary exponent with t=1

Let a=2u, u odd. For an odd q|u each root in the following table has 2^(2q)=-1 mod p. For most rows either at least one root has an invalid ordinary closure or the listed true-root closures intersect.

| q | compulsory roots |
|---|---|
| 7 | 29,113 |
| 13 | 53 |
| 17 | 137 |
| 19 | 229,457 |
| 23 | 1013 |
| 31 | 8681 |
| 37 | 593 |
| 41 | 10169 |
| 43 | 173 |
| 47 | 3761 |
| 59 | 1181 |
| 61 | 1709 |
| 67 | 269 |
| 73 | 293 |
| 79 | 317 |
| 89 | 1069 |
| 97 | 3881 |

All are exact comparisons in the table, constructed by two independent factoring/closure algorithms. The three additional primes q=29,53,83 use direct large-label witnesses:
* q=29: true root 536903681 has 49 dividing its row.
* q=53: true root 15358129 supplies ordinary prime 1535813, whose row is divisible by 27.
* q=83: true root 13063537 supplies 6531769, whose row supplies 7 directly and also 4057. The path 4057 -> 2029 -> 7 supplies another 7. All labels are prime.

For q=3 multiplicity is bounded even without any other source assumption: if 27|u, the true roots 13 and 279073 are forced since they divide 2^6+1 and 2^54+1 respectively. The first supplies 7 directly, while the second supplies it via 139537. Hence 27 does not divide u. This applies to arbitrary u, not just powers of 3.

### 4a. The four exact abundance exclusions for q=5,11,71

Use the previous report's analytic infinite-tail bound, recalled for completeness. Put F=prod_P(1+1/p) and D=(1+2^-a)(1+5^-e). Then DF=2. A complete forest with specified fixed true roots permits neither external ancestors nor repeated descendants of those roots. For a cutoff L=100000, compute eligible ordinary prime closures for every label p<=L, rejecting repeated factors, invalid child closures or intersecting child closures. Exactly 1697 closures were obtained by two methods. Delete all closures intersecting any fixed tree, or containing any absent label. Let F_fixed be the product of abundance ratios over fixed trees. In the free table define best(p)=(1+1/p)max(1,best(r) over eligible parents r of p). This is an exact maximum for one ascending path below L; allowing different paths to overlap only overestimates the total.

An ascending path p_i has p_(i+1)>=2p_i-1, hence its finite product is <(p_0+1)/(p_0-1) by comparison with 2^i(p_0-1)+1 and telescoping. By selecting one child per nonleaf, any actual forest is partitioned into paths beginning at its distinct leaves. A path beginning below L can have a tail above L of factor at most (L+2)/L. Any path beginning above L has leaf p=2^h5^w-1, h>=1,w>=0. Summing all tail increments 2/(p-1) over ALL pairs with 2^h5^w>L+1 gives a bound S=2/(L-1)*(2(w0+1)+5/4), w0=floor(log_5(L+1)): for 0<=w<=w0 sum the geometric h tail of 2^-h5^-w (<2/(L+1) each); for w>w0 the full h and w sum is <(5/4)/(L+1), and 2/(2^h5^w-2) <= [2(L+1)/(L-1)]*2^-h5^-w. The infinite product is <=1/(1-S) since prod(1+x_i)<=prod(1-x_i)^-1<=1/(1-sum x_i). Consequently any allowed F obeys

    F <= C = F_fixed prod_(p free leaf) best(p)
                 ((L+2)/L)^#free_leaves / (1-S).

The included check.py independently constructs the finite table and evaluates the recurrences with exact Fraction arithmetic. No restriction on large root labels, charge, or path length occurs.

For a>=14,e>=41, put H=(1+2^-14)(1+5^-41) >= D. The binary compulsory roots for q=5,11,71 are respectively 41; 397 and 2113; 569, all independently verified.

* If e is odd, 3 is directly supplied, excluding q=5,71 since 41 and 569 contain 3. Also 13 is necessary: the bound H*C for fixed root 3 and absent 13 is <1.863. Since 2113 contains 7 and 13 must supply 7, q=11 impossible by unique supply.
* If e=2 mod4, the five source necessarily has fixed root 13 because 5^2+1=26. The closures of 41 and 2113 intersect its tree, excluding q=5,11. For q=71, fixed roots 13,569 give H*C<1.907.
* If e=4 mod8, the five source has fixed root 313, since 5^4+1=626. Fixed roots (313,41), (313,397,2113), (313,569) give H*C<1.886, 1.990, 1.927, respectively.

Each is strictly less than 2, contrary to DF=2. The formula used to bound F is the earlier report's proved bound; decimal renderings are not used to decide inequalities. All relevant q are now covered: for a>=14 with t=1, no prime <=100 other than 3 may divide u. Also if e odd, fixed root 3 and absent 103 give H*C<2 in the exact checker, so ordinary 103 must occur and supply 13. If q=3 divided u, 13 would be directly supplied too. For e=2 mod4 the same contradiction follows from 13 being both source roots. Thus 3 does not divide u in either of these two cases.

## 5. The bounded residual a is fully eliminated

If t=1 and u is 100-smooth, for a>=14 the preceding results give u=3^j with j<=2, so a<=18. The small a<14 with t=1 are only 2,6,10. Thus all cases to check are 2,6,10,18.

Write the exact binary numerator as 5^c R2, with R2 product of ordinary true binary roots. Its entire ordinary forest is determined uniquely by their descendant closure. Let H2 be the sum of v2(p+1) on the binary ordinary forest. Since both source numerators have respective dyadic valuations 0 and 1, total dyadic ordinary mass is a; the five forest has Y=a-H2.

The source 5^e+1 always has the root r=(5^b+1)/2 where b=2^v2(e) in {1,2,4}. These roots are 3,13,313 respectively, and their complete ordinary trees use respectively 2,4,6 dyadic units. If one overlaps the binary forest, impossible by supply uniqueness. If its dyadic mass exceeds Y, impossible. If it equals Y, it exhausts the entire five ordinary forest (each row has at least one dyadic unit). Hence its only true root is r, and because 5^e+1 has dyadic valuation 1 and is coprime to 5, it equals 2r=5^b+1, so e=b<=4, contradicting e>=41.

The exact binary cases are:

| a | c | binary roots | Y |
|---|---|---|---|
| 2 | 1 | none | 2 |
| 6 | 1 | 13 | 2 |
| 10 | 2 | 41 | 4 |
| 18 | 1 | 13,37,109 | 6 |

In each case and every b, either overlap holds or the base five tree uses >=Y dyadic units, so every remaining a is excluded. Exact verification prints all 12 comparisons. This completes the asserted smooth-subfamily exclusion.

## 6. Limits and sources

The result does not bound the large prime divisors of u, nor t=20,24,>=33. In particular prime u>100 still escapes these finite congruence/packet certificates, and no claim of an absolute upper bound for the entire H2 is made. Even the exclusions on prime divisors are necessary conditions only. No Lean verification, official submission, or exhaustive priority review has been done.

- Official target checked 2026-12-15: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 .
- Previous abundance cap proof: https://github.com/miracleyacchi-lab/open-math-research/blob/ad96b18c253f7dedb5ad2f5e0afd894d6baba97d/Erdos1052/Reports/absolute-abundance-exclusion-20261215/PROOF.md
- S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part, Fibonacci Quarterly 27 (1989), 317-322: https://www.fq.math.ca/Scanned/27-5/graham.pdf . The geometric path estimate extends the squarefree odd-part approach to a single repeated 5; the infinite smooth-leaf tail and fixed-root certificate are from our preceding report. The present packet and small residual closure checks combine this with source-level compulsory root constraints.

Verification: Python standard library only. Two runs of check.py produced byte-identical output. Independent closure enumeration agrees, two max-path recurrences agree, all primality, divisibility, and exclusion comparisons are exact. No finite cutoff on a or e.
