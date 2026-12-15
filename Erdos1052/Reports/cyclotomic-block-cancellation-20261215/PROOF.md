# Cyclotomic block cancellation and a polylogarithmic divisor-count theorem
2026-12-15 JST. Paper-level all-size continuation of the assigned odd-a H2 and small-leaf packet work. Re-derivation in the odd-a stratum of tau(a), tau(e/4) = O_epsilon((log(X+3))^(2+epsilon)), with simple explicit cubic-log constant, followed by a local anchor-deletion theorem in Section 6. IMPORTANT PROVENANCE CORRECTION: the shared ledger records a stronger all-parity LOCAL-MAX theorem already on 2026-12-05 (auxiliary-prime-local-charge) and joint moving-alphabet packing on 2026-12-12. The global asymptotic exponent and joint use of small leaves are therefore NOT new project results. This report gives a shorter odd-stratum proof and derives a simultaneous local large-index-edge constraint. It is NOT an absolute upper bound on X or a and does not settle H2. No Lean verification or priority claim.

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
The asymptotic family (7) gives still stronger effective lower bounds of order exp(c_epsilon t^(1/(2+epsilon))) as t grows. The former local small-leaf-packet-budget/PROOF.md gave tau(u)<=exp(O(log(J+3)/log log(J+3))) in this regime. However, the older project-wide auxiliary-prime-local-charge-20261205 theorem already establishes the stronger local-max polylogarithmic bound in all dyadic strata. Thus neither (7) nor its concentration corollaries are claimed as a new global asymptotic order.

There is also a shared two-source group bound: choose J=Y+1 for both sources, so the same eta,K,N applies (Y>=X). Whenever either odd index part u>=K, form its groups as above. All groups in BOTH forests require different small leaves, so their combined count is <=N, not 2N. Each small u<K contributes <=2 sqrt(K) directly. Hence
 tau(a)+tau(e/4) <= 2KN+4 sqrt(K).
This bound is uniform in a,e,X and their prime-index factorization. The proof is not a numerical cutoff or an exhaustive exponent enumeration.

## 6. Local anchor-deletion theorem, independent of the total transfer
Fix ANY integer L>=1, not necessarily related to X or Y. In Section 4 replace J by 2L to define eta_L, K_L, N_L. Mark a primitive packet on either source as an ANCHOR if its actual forest contains a leaf p<exp(4 eta_L). The number of anchors across BOTH sources is <=N_L, since such leaves are exclusive and the proof of the pair-count bound in Section 4 does not use any global charge cap. Write c_d=W_d on the binary side, c_d=H_d (including direct source height) on the five side. All statements below hold simultaneously in the two source forests.

For any nonempty group I from (2) or (3) whose normalization parameter B>=K_L and which contains a nontrivial index, if sum_(d in I)c_d<=2L then at least one member is an anchor. This follows EXACTLY from (5) with its group-local bound on charge, even if all c_d outside I are unbounded. In particular, on deleting the anchors, the following constraints hold:
* If q>=K_L is any prime dividing u and d|u/q^v (q^v||u), and both packets d,dq are unanchored, then c_d+c_dq>2L.
* If q^j||d and q^(j-1)>=K_L, any unanchored packet d has c_d>2L by (3) (with the other prime-power factors of d in the coprime part).
* For any coprime block B|u, gcd(B,u/B)=1, B>=K_L, whose indices {ds:s|B} are all unanchored, that block's sum of cross charges is >2L, for every d|u/B.

This is a simultaneous local condition after deleting at most N_L primitive packets from the two forests; it does not require that their number of vertices or charges be bounded, and does not impose a uniform charge cap on the host. The anchors themselves need not have low charge. The edge inequality applies to every large q at once, not just one selected partition, and to arbitrary small-core d.

A resulting charge-distribution bound is as follows. Let u=prod q^v, R={q|u:q>=K_L}, r=|R|, and for q<K_L let j_q be the least positive integer with q^j_q>=K_L. Set
 D_small(u,L)=prod_(q<K_L, q|u)(1+min(v_q(u),j_q)).
The unanchored packets with c_d<=L have all small prime exponents <=j_q and all large prime exponents in {0,1}, by the singleton obstruction. For each fixed small-index exponent vector, the remaining allowable indices form vertices of an r-dimensional binary cube (a subset of R). The preceding edge inequality forbids two adjacent vertices from both being unanchored with c<=L. An independent subset has at most 2^(r-1) vertices if r>=1: pair vertices along any single cube coordinate, each of the disjoint pairs allowing at most one. If r=0 there is at most one. Define g(0)=1 and g(r)=2^(r-1) for r>=1.

Consequently the total number of primitive packets across both sources with c_d<=L satisfies
 #{binary low packets}+#{five low packets}
 <=N_L + D_small(a,L) g(|R_a|) + D_small(e/4,L) g(|R_e|).   (8)
The common N_L counts anchors only ONCE; the other charge sizes, u, index prime magnitudes, and actual forest vertices are unrestricted. This result is about a mixed small/large-core host and simultaneous local constraints, not a tighter global asymptotic bound than the earlier local-max theorem. For a single prime q>=K_L of multiplicity v, partitioning into pairs {d,dq} and singletons {d q^j} for j>=2 gives v*tau(u/q^v) groups. All but at most N_L groups have total cross charge >=2L+1. Hence the total cross charge J obeys
 J >= (2L+1) max(0,v*tau(u/q^v)-N_L).                (9)
More locally, every disjoint subcollection of these groups has at most N_L groups of total charge <=2L, collectively across both sources. These follow from one joint anchor set, not a separate exceptional set for each q. Neither (8) nor (9) bounds X when u is prime or has bounded divisor count. Earlier work contains closely related local-charge/packing ideas; no comprehensive novelty claim for these consequences is made.

## 7. Practical exact local bounds and a 1000-charge binary matching certificate
For concrete L it is unnecessary to use enormous Matveev constants. For beta=2,5, gamma the other base, define the exact minimum gap over j=1,...,J and integer z of |gamma^j beta^z -1|. For fixed j the minimum is attained at R_j or R_j/beta, where R_j is the unique representative in (1,beta). Both are exact rationals. The minimum delta>0 by unique factorization. Put J=2L for groups, choose the least K>=3 with 8*2^(-K)<delta/2, and use Section 4 to get F-1>delta/2 for every eligible group of local charge <=2L. No Matveev is needed for this particular finite local-budget certificate.

For individual nonbase packets all of whose index primes are >=K, normalize instead by lambda=1 for nonsquarefree d, lambda=(1+x^(-1))^mu(d) for squarefree d. The remaining Mobius terms have k>=K, so |f_d(x)/lambda-1|<4*2^(-K) by summing the geometric tail. For the corresponding delta minimize |gamma^j beta^z/lambda-1| for 1<=j<=L and lambda in {1,1+x^(-1),(1+x^(-1))^(-1)}. For binary x=2 nonunit follows from v5, for five x=625 from v313 if lambda!=1, or v2 otherwise. The same argument gives F-1>delta/2. In both cases the finite minimum involves LOCAL charge only, never a cutoff on the host's exponents or total transfer.

We now tighten the small-leaf pool exactly. For even M=10^8, enumerate all ordinary primes p<=M with p+1=2^h5^w, h>=1,w>=0, p=3 or p=1 mod3, p!=5. Trial division through isqrt(p) is exact. In odd-a H2 these are all possible leaves below M. For any real threshold B<=M, if no actual leaf is <=B, the path cap yields
 F <= 1/[1-T(B)], T(B)=sum_(eligible B<p<=M) 2/(p-1) + S_M,
 S_M=2/(M-1) * [2(floor(log_5(M+1))+1)+5/4].
The tail estimate from global-prefix-cover follows by summing geometric h tails for each w and then the w tail. Count actual distinct paths starting at leaves; their product <=1/(1-sum increments). For any target gap g>0, choose a prefix of the eligible leaf list so T(B)<g/(1+g). Then F-1>g forces at least one of these leaves. This is a rigorous all-size tail, not a primality search cutoff on actual forests. For nonbase packets 3 and 79 are unavailable by their fixed base ownership (3 binary, 313->157->79 five), so delete both if present in the necessary prefix.

Exact results from finite_local.py:
 L        group K  group max leaf  group anchors    individual K  max leaf  nonbase anchors
 1          7          31              4                9           127         4
 4         10         199              7               10           199         5
 16        11        1249              9               12          1279         8
 32        12        1999             11               12          1279         8
 100       14        8191             14               14          8191        12
 256       14        8191             14               17         51199        17
 1000      17       79999             20               19        199999        21
The "group" columns apply to local group charge <=2L and (2)/(3) with B>=K. Thus for example delete at most 20 anchored primitive packets in BOTH forests, and every edge corresponding to q>=17 has sum of charges >2000. The individual columns apply to nonbase packets with charge <=L and all index primes >=K, in either source; the last column counts the shared possible leaf pool after deleting base leaves. At most 21 SUCH packets across BOTH sources can have charge <=1000. This is an explicit practical local refinement of the earlier rank-free large-index-prime theorem, not an unrestricted count of all low-charge packets with small index primes.

### Stronger binary-only certificate using large minimum index
The prior source-bundle theorem proves every prime divisor of odd a exceeds 100 (the elementarily excluded classes q=3 or q=2 mod3 plus exact compulsory root-to-3 paths for all remaining q<=100). Hence in every binary nonbase packet
 |f_d(2)/lambda-1|<epsilon=4/2^101,
 lambda=1,3/2,2/3 for nonsquarefree, squarefree mu=+1,-1 respectively.
For each integer j=W_d in 1,...,1000 (j>=2 in squarefree types), let R=R(j,lambda) be the unique representative of 5^j 2^z/lambda in (1,2). The exact code verifies 1-R/2>epsilon for EVERY such j. Since F_d>1, S/ lambda = (f_d/lambda) F_d >1-epsilon, so S/lambda >=R. Moreover F_d<3/2 by the fixed root 3 and F_binary<2. Reject R>= (3/2)(1+epsilon). Otherwise
 F_d-1>R-1-2 epsilon
by |S/lambda-1|<=F_d-1+F_d epsilon. Apply the exact prime-leaf tail with this per-charge gap. For each type and potential required leaf p, record the least eligible j forcing a prefix that includes p (or cost 1001 if none). The resulting distinct possible leaf tokens are:
 p       nonsq   sq+   sq-
 7         1      2     2
 19        1      2     2
 31       13      2     5
 127      25      5    20
 199      28      5    20
 499      28     36    51
 1249     87     36    51
 1279    146     36    51
 1999    146    387    51
 4999    146    387   402
 5119    146    387   402
 8191   1001   1001   402
 12799  1001   1001   402
 20479  1001   1001   402
 31249  1001   1001   402
 49999  1001   1001   402
 51199  1001   1001   402
 79999  1001   1001   402
 81919  1001   1001   402
The costs are necessary lower bounds, not existence assertions. Any nonbase binary packet with W<=1000 consumes one of these leaves, with W>=its table cost. Distinct packets consume distinct leaves. In particular at most 19 nonbase binary packets have W<=1000, and at most 11 low-charge packets of the first TWO types COMBINED. This holds even when the other packets' charges are unbounded. Use baseline 1001 for every d>1, and a discount of at most 1001 minus the table cost per assigned leaf. The sum of the maximal discounts over all nineteen tokens is exactly 15346. Hence
 X >= 1001(tau(a)-1)-15346.                            (10)
One can also respect the exact capacities N0=tau(a)-2^omega(a), N+=2^(omega(a)-1)-1, N-=2^(omega(a)-1) in the finite maximum-weight matching. The executed DP gives for squarefree a of rank 1,...,8 the lower bounds 2,6,106,2560,16177,48209,112273,240401, respectively; keep the maximum with previous independent bounds including X>=33. This substantially strengthens the concrete earlier 25-per-packet lower budget in high divisor-count odd-a cases, although the prior project asymptotic polylog upper bound on tau(a) is stronger for sufficiently large X. Equation (10) is a lower bound on X, not its absolute cap. The remaining bounded-divisor-count cases, notably arbitrary large prime a, are not eliminated.

## 8. Scope and validation
The grouping argument is independent of the prefix cutoff used in global-prefix-cover and avoids increasing it. It rederives an all-size constraint on divisor counts and provides the explicit anchor-deletion/independent-set formulation of the local constraints in Section 6, as well as restrictions on index factorizations (in particular v_q(u)+1<=tau(u), 2^omega(u)<=tau(u)). It does NOT bound the magnitudes of index primes q, prove bounded X, exclude arbitrary prime a, or handle the even-a strata. The earlier W_d positivity and e=4 mod8 reductions are paper-level dependencies; no Lean recheck or comprehensive priority audit.

Run python3 check.py and python3 finite_local.py (standard library). The finite_local.py computation verifies all rational local gaps, all candidate prime leaves through M by exact trial division, the analytic tail comparisons, the binary type cost table and matching. Two identical outputs retained. Two byte-identical executions: 41,517 partition controls covering 82,171 groups, 2,804 exact rational normalization identities, 1,402 independently checked polynomial identities, 1,600 abstract anchor cube controls, and a rational Matveev coefficient check. Controls check the combinatorial/normalization implementation, not existence of solutions, and do not replace the preceding universal derivation.

Sources:
- Assigned H2 and shared ledger: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/LEDGER.md
- Odd-a packet positivity (Sections 2-3): https://github.com/miracleyacchi-lab/open-math-research/blob/9225ef4e68f47f68c386815384280eba9d5372d5/Erdos1052/Reports/odd-packet-escape-20261215/PROOF.md
- Odd-a e restriction, transfer identities: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Stronger prior all-parity local-max theorem: https://github.com/miracleyacchi-lab/open-math-research/blob/3631f941f8398ffedf5cbde7bc09ecf1eea70a45/Erdos1052/Reports/auxiliary-prime-local-charge-20261205/PROOF.md
- Prior joint moving-alphabet packing: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/joint-moving-alphabet-packets-20261212/PROOF.md
- Large-index-prime divisor exclusion: https://github.com/miracleyacchi-lab/open-math-research/tree/main/Erdos1052/Reports/source-packet-smooth-exclusion-20261215
- Former subpower theorem: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/small-leaf-packet-budget-20261215/PROOF.md
- Matveev's product estimate, Theorem 3 in Bravo-Herrera (2020), Mathematica Bohemica 145, pp.19-32: https://www.dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf
- Graham path comparison: https://www.fq.math.ca/Scanned/27-5/graham.pdf
