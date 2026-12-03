# At least two repeated odd prime divisors for a unitary triperfect number

**Theorem.** If the unitary divisor sum of a positive integer n is 3n, at least two distinct odd primes divide n to exponent at least two.

An odd n>1 has even unitary divisor sum, and n=1 fails. Consider therefore an even n and write a for the exponent of 2. Each odd prime-power block contributes an even factor to the divisor sum. Hence at most a distinct odd primes occur if the multiplier is 3. For a≤4 the abundance is bounded above by (3/2)(4/3)(6/5)(8/7)(12/11)<3. Assume henceforth a≥5.

## The reverse paths

Suppose there is precisely one repeated odd prime ℓ, with exponent e≥2. Let P consist of the other odd prime divisors. If the odd part is squarefree, take P to be all odd prime divisors and omit the prime power ℓ^e throughout. Write U for the closure from the genuine source 2^a+1 and, when present, ℓ^e+1, adjoining all ordinary prime divisors of p+1 of each reached ordinary p. Ordinary means odd and different from the exceptional ℓ when it is present.

Every p in P must occur as a factor of a source or of q+1 for some larger q in P. Following larger suppliers terminates at a source. Thus P is contained in U. Conversely, as the actual divisor sum is 3n, ordinary primes reached directly from actual blocks belong to P or equal 3. A possible extra 3 generates no further odd primes. Consequently U equals P or P together with 3. Adding an extra 3, if needed, multiplies the product of the actual source and vertex factors by 4, preserving every odd valuation. Every ordinary label has at most one incoming occurrence from ordinary vertices except that 3 can have up to two. If ℓ=3, every ordinary label has at most one.

At each nonleaf p choose one ordinary child q dividing p+1. Then p≥2q−1, so ascending paths terminate. In reverse the selected forest consists of vertex-disjoint chains rising from the leaves, except for a possible second branch at 3. Indeed each vertex has at most one downward successor and at most one upward successor other than the stated exception. When 3 is ordinary it is itself a leaf. A leaf must have the form 2^hℓ^w−1 with h≥1,w≥0, or 2^h−1 in the squarefree case. This permits a simultaneous upper bound on all ascending chains by allowing every eligible leaf and choosing the costliest chain for each independently.

## A rational certificate for all primes and chain lengths

Fix T=12000 and precision b=10^9. For each ordinary prime q≤T compute an integer C(q) in descending prime order. The own-vertex log cost is bounded by

$$
 u(q) = 1/q-1/(2q^2)+1/(3q^3).
$$

This bounds log(1+1/q) by the alternating series. A path beginning at any prime p has sum of log costs at most 2/(p−1), because its i-th term is at least 1+2^i(p−1). For a parent p>T of q we have p=2kq−1 and k≥1+⌊(T+1)/(2q)⌋. Denote the least such integer value of p by p₀, without requiring it to be prime. Form the multiset consisting of C(p) for each ordinary prime parent p≤T, and two copies of ⌈2b/(p₀−1)⌉. Set C(q)=⌈bu(q)⌉ plus the largest member. This is an upper bound on b times the log cost of any chain starting at q. The duplicate tail entry also bounds the case in which two distinct possible branches at 3 both start beyond T. If 3 is ordinary, add to the final sum the second-largest member of its parent multiset, divided by b. When two branches occur this and the ordinary maximum at 3 cover both distinct immediate parents; when fewer occur the additional quantity is harmless.

Sum C(q)/b over all eligible prime leaves q≤T. For leaves q>T put x=q+1. The entire chain from such a leaf contributes at most 2/(x−2) ≤ K/x, where K=2(T+2)/T since x≥T+2. For every included w with ℓ^w≤T+1 the first unresolved exponent h satisfies 2^hℓ^w>T+1 with h≥1. The geometric tail over subsequent h is 2^(1−h)/ℓ^w. For the remaining w beginning at w₀, all h≥1 are allowed and the tail is ℓ^(1−w₀)/(ℓ−1). These quantities multiplied by K bound all large leaves, ignoring primality. With only Mersenne leaves use just the w=0 term.

For ℓ<101 the sieve and recurrence can be performed separately. For any ℓ≥101 run the recurrence with every odd prime eligible and only Mersenne leaves initially. For the positive-w leaves in this case every x≥202, hence 2/(x−2)≤(202/100)/x. Since the sum of 1/x over h,w≥1 is 1/(ℓ−1), the additional log cost is at most 202/10000. All prime factors omitted from P only increase this upper bound when reinstated in U. The bound on the binary source abundance factor is 33/32, and that on the additional exceptional source is 1+1/ℓ². Multiply these by exp of the obtained log bound.

The [exact certificate](verify_triperfect.py) bounds exp by degree twelve with the tail bounded by the degree-thirteen term divided by one minus the argument over fourteen. All arithmetic uses integers and rational numbers. The resulting upper bounds for the abundance, rounded upwards, are as follows.

| Case | Upper bound |
| --- | ---: |
| Odd prime ℓ<101, largest bound at ℓ=3 | 2819832/1000000 |
| Every prime ℓ≥101 | 2748068/1000000 |
| Squarefree odd part | 2692850/1000000 |

Each bound is strictly below 3. This excludes the proposed factorization of a unitary triperfect number. The condition concerns the multiplier 3. Its role for the original multiplier 2 is methodological: bounded excess odd valuations turn the prime-factor graph into a union of ascending chains with a controlled number of branches.

## Corollary for all larger integer multipliers

Any integer n satisfying σ*(n)=kn for an integer k≥3 has at least two distinct repeated odd prime divisors.

To cover k≥4, first exclude odd n: if n has t≥1 distinct odd prime factors then σ*(n)/n ≤ (4/3)^t < 2^t, whereas 2^t divides σ*(n) and hence divides k. Also n=1 gives k=1. For an even n with at most one repeated odd prime use the conventions for P,U above. The same ascending-supplier argument proves P is contained in U even for general k. The abundance A(U) for the canonical closure is therefore at least the actual abundance k. Its source and ordinary-vertex product contains every actual factor of σ*(n), so its supplies at 2 and, when present, ℓ dominate those of σ*(n).

If k is even and there is a repeated odd prime ℓ, the two weak inequalities in [the uniform criterion](VARIABLE_PRIME.md) both hold. It follows that A(U)=2, contrary to A(U)≥k. If the odd part is squarefree and nontrivial, distinguish any odd prime divisor ℓ with e=1. The uniform criterion then applies to this choice as well. A pure power of two has abundance less than 2.

Now suppose k is odd and at least 5. When a≤4 the number of distinct odd primes is at most a because v₂(σ*(n))=a, and the small-a abundance bound above applies. For a≥5 let E be the sum of the excess ordinary multiplicities in the canonical U and D the corresponding product. The exact factorization of A(U) gives

$$ A(U) = 2^{B_2-a} ℓ^{B_ℓ-e} D ≥ D ≥ 3^E. $$

Omit the ℓ factor for the squarefree odd part, treating every odd prime as ordinary. Nonnegativity of the two valuation exponents follows from the supplies of the actual n.

The bounds already established in this directory give A(U)<4(5/4)^E, uniformly for a≥5. With a repeated odd prime ℓ≠5 this is exactly the E-dependent bound in [the uniform proof](VARIABLE_PRIME.md); for ℓ=5, equation (2) of [the fixed-prime proof](PSEUDOFOREST_BALANCE.md) gives S<10/9+(13/66)E and source factor at most (33/32)(26/25). For the squarefree odd part, equation (1) of [the single-source proof](ONE_SOURCE.md) gives S<1.064+(13/66)E and binary source factor at most 33/32. Both remaining constant bounds are smaller than 4 after multiplication by the corresponding exponential, and exp(13/66)<5/4. At E=2 the upper bound is 25/4<9 and thereafter 3^E grows faster. Hence E≤1 and A(U)<5, contradicting k≥5. Together with the reverse-path certificate for k=3 this proves the corollary. It imposes a structural condition on unitary multiperfect numbers. The finiteness of unitary perfect numbers concerns the multiplier 2 and remains open.
