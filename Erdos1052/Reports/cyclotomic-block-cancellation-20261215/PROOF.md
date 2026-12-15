# Cyclotomic block cancellation and a polylogarithmic divisor-count theorem
2026-12-15 JST. Paper-level all-size continuation of the assigned odd-a H2 and small-leaf packet work. New result: for every epsilon>0, tau(a), tau(e/4) = O_epsilon((log(X+3))^(2+epsilon)), with effective constants, and a simple explicit cubic-log bound. This replaces the previously obtained subpower-in-X estimate in THIS odd-a stratum. It is NOT an absolute upper bound on X or a and does not settle H2. No Lean verification or priority claim.

## 1. Exact setting and nonvanishing
Use the earlier odd-transfer-coloring result: a=v2(n) odd, e=v5(n)=4 mod 8, e>=41, and n=2^a 5^e prod p over distinct ordinary primes outside 2,5. The balance equation is
 (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod p.
Every ordinary prime has one supplier and the children of its row are the ordinary factors of p+1, each once. The source-factor forests are pairwise disjoint. Put X=sum binary own five-charges, Y=sum five-side own dyadic heights. Prior identities give Y=floor(X log_2 5), X>=33, a>=Y, e>=X. All ordinary abundance products are <2.

For each source put beta=2 or 5, E=a or e, b=1 on binary side and b=4 on five side, u=E/b odd, x=beta^b. The source numerator is the product over d|u of
 Q_d=Phi_(2d)(x).
Write F_d for the abundance of its complete ordinary forest. Incorporate any direct source smooth factors of Q_d into H_d,W_d in addition to the sums of own row heights/charges. Then
 Q_d F_d=2^H_d 5^W_d.
For odd a, all binary Q_d are odd and 5-free; total W_d=X. On the five side all Q_d are 5-free, and the only direct two-factor is a single 2 in Q_1=626. Hence total H_d=Y+1. Every five packet has ordinary support: Q_1=2*313, and for d>1 Q_d is odd, 5-free and >1 (e.g. from its cyclotomic root product with x=625). Therefore every five packet has H_d>0. On the binary side the earlier odd-packet-escape theorem shows W_d>=1 for every d>1 (>=2 for nontrivial squarefree d), and d=1 is the root 3. That previous paper-level theorem, including its pure 3-free cap and normalization nonvanishing, is a dependency checked in the local report. We only use its positivity, not any bound on the size of d.

Let f_d(z)=Phi_(2d)(z)/z^phi(d), for odd d and real z>1. Mobius inversion of z^d+1 gives
 f_d(z)=prod_(k|d) (1+z^(-k))^mu(d/k).
Since the sum over all positive k of z^(-k) is 1/(z-1), the signed product lies between 1-1/(z-1) and 1/(1-1/(z-1)) when z>2. In particular for z>=4,
 |f_d(z)-1| <= 1/(z-2) <= 2/z < 4/z.              (1)
This is independent of d and of its number of divisors.

## 2. Block cancellation identities
For coprime odd positive integers d,B,
 prod_(s|B) Phi_(2ds)(x) = Phi_(2d)(x^B),             (2)
 prod_(s|B) f_(ds)(x) = f_d(x^B).
Indeed a complex root of Phi_(2d)(x^B) has order 2ds for exactly some s|B: if its order is m then m/gcd(m,B)=2d. Coprimality and B odd give m=2ds, with s|B, and conversely. All roots simple in characteristic zero. Degree matching follows from sum_(s|B) phi(ds)=phi(d) B. This proves both identities.

For odd prime q not dividing d and j>=1,
 Phi_(2d q^j)(x)=Phi_(2dq)(x^(q^(j-1))),
 f_(d q^j)(x)=f_(dq)(x^(q^(j-1))).                  (3)
For j=1 trivial; for j>1 the same order computation forces full q-adic order q^j. Degree matching follows from phi(dq^j)=q^(j-1)phi(dq). These are exact integer/polynomial identities, not approximations or assumptions about primes in the source numerator.

## 3. Disjoint group partition at arbitrary threshold K>=3
For an arbitrary odd u>=K, partition all d|u into disjoint nonempty groups I, whose normalized product is
 prod_(k in I) f_k(x)=f_d(x^B) with B>=K.            (4)
Every group contains at least one k>1. There are two cases.

(A) Some full prime power q^v||u is >=K. Let j0 be the least j>=1 with q^j>=K; j0<=v. For each d|u/q^v, group the indices d,dq,...,dq^j0 by (2), with B=q^j0. For each j>j0 place d q^j in its own group; (3) has B=q^(j-1)>=K. All groups have size <=j0+1<=2+ln K/ln 3<=2K, and the partition is complete.

(B) Every full prime power q^v||u is <K. Multiply full prime powers one by one until their product B first reaches K; possible since u>=K. Then K<=B<K^2 and gcd(B,u/B)=1. For each d|u/B take the group {ds:s|B}, by (2). Each group has size tau(B)<=2 sqrt(B)<2K. All these groups are disjoint and cover all divisors of u.

Thus each group size <=2K. More strongly, for every epsilon>0, every group size <=A_epsilon K^epsilon with an effective constant independent of u. In (A) this follows from the logarithmic bound; in (B) use tau(m)<=C_delta m^delta for delta=epsilon/2. An elementary effective proof of the latter is to bound each (v+1) by 2^v<=q^(delta v) for q>=2^(1/delta); for smaller q use (v+1)q^(-delta v)<=(1-2^(-delta))^(-2) and their finite number. When u<K the same standard bounds directly apply to tau(u); no group is needed.

## 4. Every group consumes a distinct small smooth leaf
Let J=X for the binary side and J=Y+1 for the five side. Define
 C=10^10, ell=1+ln(4(J+2)), eta=C ell, K=ceil(10 eta), N=ceil(144 eta^2).
Assume u>=K and form the partition. For any group I let H,W be sums of its corresponding packet heights/charges, F=prod F_k its ordinary abundance, D=b sum_(k in I) phi(k), and f=prod f_k(x). Then
 1<=F<2, f=f_d(x^B), S=2^H5^W/beta^D=f F.
In the binary case S!=1 because W>0 by Section 1 and the nontrivial index in every group. In the five case H>0. By (1), |f-1|<4*2^(-K), hence 1/2<f<2 and 1/2<S<4. In the binary case W<=J and |H-D|<3J+3 from this latter interval; in the five case H<=J and |W-D|<J+2. Thus the exponents of S=2^r 5^s are bounded by 4(J+2).

Use Matveev's rational positive product-form estimate with degree 1, t=2, height bounds 1,2, exponent bound 4(J+2). The coefficient 1.4*30^5*2^4.5*2 is smaller than C (as is checked with an integer upper estimate in check.py). If an exponent is zero the nonunit power also satisfies the stated gap directly. Thus
 |S-1|>exp(-eta).
But |S-1|<=F-1+F|f-1|<F-1+8*2^(-K), and 8*2^(-K)<(1/2)exp(-eta) since K>=10 eta and eta>=5. It follows that
 F-1>(1/2)exp(-eta).                                (5)
This avoids the earlier small-normalization-core issue: the group products automatically cancel ALL small-index cyclotomic errors, even for composite d with many small prime factors.

We give the entire small-leaf argument for the union of trees of this group. Select one child at each nonleaf to partition into distinct ascending paths starting at distinct leaves L. On each such path starting at p, successive labels r_next>=2r-1. The sum of reciprocal labels is <=2/(p-1). A leaf satisfies p+1=2^h 5^w, h>=1,w>=0; distinct leaves have distinct pairs. If all leaves are >=P>=3, then using F<2,
 F-1 <= F ln F < 4 sum_L 1/(p-1)
      <= 8 sum_(h>=1,w>=0, 2^h5^w>=P) 2^(-h)5^(-w)
      < 48 P^(-1/2).
Here p-1>=(p+1)/2 for p>=3, and the double geometric sum of 2^(-h/2)5^(-w/2) is <6. If all leaves were >=exp(4 eta), this would contradict (5), since 48 exp(-2 eta)<(1/2) exp(-eta). Hence each group has a leaf p<exp(4 eta). Such a leaf has both h,w<10 eta because ln(p+1)<5 eta and ln2,ln5>1/2. At most 144 eta^2 pairs are available. The groups use disjoint packet supports by unique ordinary supply, so they consume DISTINCT leaves. Therefore the number of groups is <=N, regardless of all source exponents or forest sizes.

## 5. New unconditional divisor-count bounds within odd-a H2
If u>=K, Section 3 and Section 4 imply tau(u)<=2KN. If u<K then tau(u)<=2 sqrt(K)<=2KN as well. In particular, using K<=11 eta and N<=145 eta^2, for either side
 tau(u)<=3190 eta^3 = 3190*10^30 (1+ln(4(J+2)))^3.  (6)
The same reasoning with the effective A_epsilon gives
 tau(u)=O_epsilon( (1+ln(J+2))^(2+epsilon) ).          (7)
Thus, for every epsilon>0,
 tau(a)+tau(e/4)=O_epsilon((ln(X+3))^(2+epsilon)),
because Y=floor(X log2 5)<3X. In particular, letting t=tau(a), the binary bound (6) implies
 X >= (1/4) exp((t/(3190*10^30))^(1/3)-1) - 2.
The asymptotic family (7) gives still stronger effective lower bounds of order exp(c_epsilon t^(1/(2+epsilon))) as t grows. The former small-leaf-packet-budget/PROOF.md only gave tau(u)<=exp(O(log(J+3)/log log(J+3))) in this regime. This new result is polylogarithmic, not merely subpower.

There is also a shared two-source group bound: choose J=Y+1 for both sources, so the same eta,K,N applies (Y>=X). Whenever either odd index part u>=K, form its groups as above. All groups in BOTH forests require different small leaves, so their combined count is <=N, not 2N. Each small u<K contributes <=2 sqrt(K) directly. Hence
 tau(a)+tau(e/4) <= 2KN+4 sqrt(K).
This bound is uniform in a,e,X and their prime-index factorization. The proof is not a numerical cutoff or an exhaustive exponent enumeration.

## 6. Scope and validation
The new grouping argument is independent of the prefix cutoff used in global-prefix-cover and avoids increasing it. It provides an all-size constraint on divisor counts and on the shape of index factorizations (in particular v_q(u)+1<=tau(u), 2^omega(u)<=tau(u)). It does NOT bound the magnitudes of index primes q, prove bounded X, exclude arbitrary prime a, or handle the even-a strata. The earlier W_d positivity and e=4 mod8 reductions are paper-level dependencies; no Lean recheck or comprehensive priority audit.

Run python3 check.py (standard library). Two byte-identical executions: 41,517 partition controls covering 82,171 groups, 2,804 exact rational normalization identities, 1,402 independently checked polynomial identities, and a rational Matveev coefficient check. Controls check the combinatorial/normalization implementation, not existence of solutions, and do not replace the preceding universal derivation.

Sources:
- Assigned H2 and shared ledger: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/LEDGER.md
- Odd-a packet positivity (Sections 2-3): https://github.com/miracleyacchi-lab/open-math-research/blob/9225ef4e68f47f68c386815384280eba9d5372d5/Erdos1052/Reports/odd-packet-escape-20261215/PROOF.md
- Odd-a e restriction, transfer identities: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Former subpower theorem: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/small-leaf-packet-budget-20261215/PROOF.md
- Matveev's product estimate, Theorem 3 in Bravo-Herrera (2020), Mathematica Bohemica 145, pp.19-32: https://www.dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf
- Graham path comparison: https://www.fq.math.ca/Scanned/27-5/graham.pdf
