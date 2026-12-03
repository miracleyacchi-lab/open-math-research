# An explicit five-budget surplus and arbitrarily large binary exponents

Let a=2s, and let B₂,B₅ be the valuations from expanding each distinct ordinary label in the genuine two-source closure exactly once. An ordinary label differs from 2 and 5. Let M₂ be the product, over distinct ordinary binary roots p, of the part of p+1 coprime to 10, with multiplicity *within* each p+1. This definition continues to make sense when two different parents share an ordinary child.

## A complete small counterexample to a numerical extrapolation

At s=561=3·11·17 and e=43 the binary exponent is a=1122. The full ordinary closure contains 175 different primes. It has B₂=320 and **B₅=57**. Thus d₂=a+1−B₂=803 while the five supply exceeds its target by 14. There are 238 excess incoming ordinary occurrences. The binary source has 30 distinct ordinary prime factors. Its M₂ exceeds 10^319 times s². The exact 325-digit integer is printed by the [verifier](verify_supply.py).

The pair satisfies the [numerical exponent conditions in the stated H2 definition](../../Research/legacy/phase9/target_H2.txt). It also passes the additional odd-e restrictions 5∤s, 9∤s, s>3 and every prime divisor of s congruent to 1 or 3 modulo 8; 43 is prime and congruent to 1 modulo 6. It contradicts an extrapolation of B₅<e from the [earlier 65-row grid](../global-budget-20261204/EXPERIMENT.md). It is an instance of the numerical filters only. A genuine solution must have both budgets exact and all ordinary multiplicities equal to one.

Five admissible choices for e on the same binary data give the following exact valuations, where E denotes excess ordinary multiplicity.

| e | B₂ | B₅ | Size of closure | E |
|---:|---:|---:|---:|---:|
| 43 | 320 | 57 | 175 | 238 |
| 61 | 351 | 53 | 184 | 247 |
| 67 | 350 | 51 | 186 | 250 |
| 73 | 343 | 56 | 183 | 261 |
| 79 | 337 | 57 | 182 | 261 |

## A divergent family even after imposing large M₂

For each integer j≥0 take s=561·17^j and e=43. The original binary source 4^561+1 divides 4^s+1 since the quotient of the exponents is odd. The old and new five sources coincide. Every original label and its five-adic contribution remains. Hence B₅≥57 throughout. The [deficit monotonicity theorem](DIVISIBILITY.md) also gives **a+1−B₂≥803 throughout**. All the numerical filters above persist.

For i=1,…,j let n=17^i, m=17^(i−1) and put Cᵢ=(4^n+1)/(4^m+1). The alternating sum for Cᵢ equals 17 modulo 5, since 4^m is −1 there. Thus there is a prime pᵢ dividing Cᵢ whose residue modulo 5 lies outside {1,−1}. Also Cᵢ divides 4^s+1. The order of 2 modulo pᵢ is 4·17^i. Indeed 2^(2n)=−1 there, so its order has the form 4·17^k with k≤i. If k<i, then 4^m=−1 modulo pᵢ, and the alternating sum implies pᵢ divides 17. But 4^n+1 is coprime to 17 since the order of 2 modulo 17 is 8 and n is odd. This proves the order assertion. The pᵢ are distinct, pᵢ≡1 modulo 4, and 5∤pᵢ+1. Their immediate ordinary parts are therefore (pᵢ+1)/2≥2·17^i+1, independently of all collisions below them. Consequently

$$ M_2\ge\prod_{i=1}^j(2\cdot17^i+1)>17^{j(j+1)/2}\qquad(j\ge1). $$

In particular M₂/s^d tends to infinity for every fixed real d>0 while B₅≥57 and d₂≥803. We do not factor the large members of this infinite family. The lower bounds follow by divisibility and order.

## A large five-adic charge at a single primitive root of prime index

For a prime-index control put

$$ s=690365733330144948354245570953935384750366210937, $$
$$ p=4s+1=5094\cdot5^{64}-1
   =2761462933320579793416982283815741539001464843749. $$

Both s and p are certified prime. We have s≡1 modulo 8 and p≡5 modulo 8. Euler's criterion at p gives 2^(2s)=−1 modulo p; the verifier also checks this congruence directly. The order must be 4s, as order 4 would force p=5. Hence p is a genuine primitive binary root and v₅(p+1)=64. The contribution of this one root and the previously known five closure at e=43 already yields B₅≥75: the binary source contributes one 5, the complete five-source closure contributes ten, and p is a distinct additional label. This example passes the preceding numerical filters with a prime s. Only a lower bound for its B₅ is asserted. Its full closure and M₂ are not needed.

## Intermediate grid and certificate data

For fixed e=43 take **every** odd index 91≤s≤249 with 5∤s, 9∤s, and prime divisors all equal to 1 or 3 modulo 8. All 22 resulting source closures are completely factored. Every index gives B₅<43; the maximum is 38 at s=241 and the minimum is 17 at s=97. The 22 exact rows, including B₂ and the number of labels, are printed by the verifier. The initial 20-second factorization pass reached its limit only at s=241; the second pass completed this row. The survey does not locate the first crossing over all s>249.

The binary source factors for these rows and s=561 were initialized from the 2LM Cunningham tables and independently verified by integer multiplication and primality certificates. Recursively factoring p+1 gave each full closure. The [new data](supply_certificates.json) contain 670 extra complete factorizations and 1,409 additional primality certificates (largest prime 241 bits). They supplement the [shared earlier certificates](../global-budget-20261204/pseudoforest_factors.json). No probable-prime assumption enters the final checks. For each large p, the certificate supplies a factor F of p−1, F²>p, with recursively proved prime factors. For each prime q dividing F, an order witness b has b^(p−1)=1 modulo p and b^((p−1)/q)−1 coprime to p. Every prime divisor r of p therefore has F dividing r−1, which excludes a proper factor r≤√p. The five known unitary-perfect controls are also recomputed from their certified prime powers. [Cunningham Project tables](https://homes.cerias.purdue.edu/~ssw/cun/index) · [Reformatted 2LM source at the exact snapshot used](https://github.com/postvakje/Reformatted-Cunningham-Project-tables/blob/dff2e282ff15399b16b4fb840a410aa2a37076b7/pmain422_table2LM.json)

Reproduce with Python 3 by running verify_supply.py. In addition to these cases it checks all 2,051 proper comparable pairs with 1≤a≤32, 1≤e≤20 and both coordinate ratios odd integers. These include 740 fixed-e comparisons and 608 fixed-a comparisons. All comply with the joint deficit bound and both coordinate monotonicities. The success marker is SUPPLY_AND_DIVISIBILITY_PASS.

The later, perfection-dependent small-core theorem forces $3\nmid s$ in the odd-$e$ branch. Thus $s=561$ fails that extra condition. In the prime index example $p=4s+1$ is 2 modulo 3, so its successor would resupply the 3 supplied by $5^{43}+1$. Neither is a counterexample under the full hypothesis of unitary perfection or after all possible necessary closure tests. The [finite-set avoidance construction](OBSTRUCTIONS.md) describes which particular tests can be imposed simultaneously on further counterexamples. [Prior small-core theorem, Section 4](../../Research/undated/global-followup/erdos1052_global_followup_proof.md)
