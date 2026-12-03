# Monotonicity of each valuation deficit on odd multiples

For positive integers a,e let U(a,e) be the set of primes other than 2 and 5 reached from 2^a+1 and 5^e+1 by repeatedly taking ordinary prime divisors of p+1. Each distinct ordinary label is expanded once. Put T=(2^a+1)(5^e+1)∏(p+1), with the product over U. Define

$$ B_2=v_2(T),\quad B_5=v_5(T),\quad d_2=a+1-B_2,\quad d_5=e-B_5. $$

**Theorem.** For all positive a,e and odd positive integers u,v,

$$ d_2(ua,e)\ge d_2(a,e),\qquad d_5(a,ve)\ge d_5(a,e). $$

The other budget moves oppositely along each coordinate: B₅(ua,e)≥B₅(a,e) and B₂(a,ve)≥B₂(a,e). In particular, a positive deficit excludes every odd multiple along that coordinate from unitary perfection. The theorem uses both actual sources, allows ordinary collisions, and applies to both parities of e.

## Comparing two nested closures

More generally let (a′,e′)=(ua,ve) with u,v odd. Primes, valuations and deficits with primes on their symbols refer to the enlarged pair. Both original source factors divide their enlarged counterparts. Thus U⊂U′, T divides T′, and each formerly supplied occurrence remains available. For c(p)=v_p(T) let E=Σ(c(p)−1), D=∏p^(c(p)−1) over U, and put

$$ A=(1+2^{-a})(1+5^{-e})\prod_{p\in U}(1+1/p). $$

Then A/2=2^(−d₂)5^(−d₅)D. The corresponding differences satisfy

$$ \Delta E=\sum_{q\in U}(c'(q)-c(q))+
                \sum_{q\in U'\setminus U}(c'(q)-1)\ge0,
       \qquad D'/D\ge3^{\Delta E}. $$

Consider only the new labels. For every new vertex p with any ordinary child designate one such child. When that child belongs to U cut the edge. Among designated parents of each new child keep one and cut the rest. The first kind of cut contributes an occurrence to the first sum, while the extra parents of each new child are bounded by the appropriate summand of the second sum. Thus at most ΔE edges have been cut. The remaining forest is a disjoint union of ascending chains, each starting either at a true new leaf or at a cut parent. Each step q to p upwards satisfies p≥2q−1. The chain abundance starting at n is at most (n+1)/(n−1), by multiplying the bounds 1+1/(1+2^i(n−1)) and telescoping. A cut parent is at least 7 because ordinary labels start at 3 and 3 has no ordinary child. Its chain costs at most 4/3. For a true leaf 3 the first parent, if present, is at least 11 since 5 is excluded. The 3-chain therefore costs at most (4/3)(12/10)=8/5.

For all true prime leaves p=2^h5^w−1, h≥1,w≥0, the product of their chain bounds, using 8/5 at 3, is strictly less than 11/4. For completeness the finite rectangle 1≤h≤7,0≤w≤3 yields the primes 3,7,19,31,79,127,199,499,1999. The product there equals 13107200000000/4901062098933. Outside the rectangle the log cost log(x/(x−2)), x=2^h5^w, is ≤2/(x−2)≤(256/127)/x. Summing the two geometric tails gives at most (256/127)(5/512+1/500)=753/31750. Multiplication by 1/(1−753/31750), an upper bound on the exponential, proves the stated strict bound. When 3 already belongs to U the new true leaves omit this factor 8/5, giving the smaller bound 55/32.

The two source abundance factors are nonincreasing under enlargement. Set C=55/32 if 3 belongs to U, and C=11/4 otherwise. It follows that

$$ {A'\over A}<C(4/3)^{\Delta E},\qquad
  2^{d'_2-d_2}5^{d'_5-d_5}> C^{-1}(9/4)^{\Delta E}. \tag{1} $$

With a fixed, d′₂−d₂=−(B′₂−B₂)≤0. Since C<5, the integer exponent d′₅−d₅ must be nonnegative. With e fixed, (1) yields

$$ 2^{d'_2-d_2}>C^{-1}5^{B'_5-B_5}(9/4)^{\Delta E}. \tag{2} $$

This implies d′₂≥d₂ whenever C<2, or whenever either ΔE or B′₅−B₅ is positive. For instance C<2 always holds for odd e, since 3 divides 5^e+1. If 3 already occurs and ΔE≥1 then d′₂≥d₂+1. Likewise if B′₅−B₅ is positive then (2) quantifies how much the competing deficit must increase.

## The remaining collision-free, zero-five-cost extension

It remains to prove the binary assertion when e is fixed, ΔE=0 and B′₅=B₅. There are no cuts, and every new prime p has 5∤p+1, as its valuation contribution would otherwise increase B₅. Thus all new labels avoid the residue 4 modulo 5, and each new leaf is a Mersenne prime. The following finite chain bound applies regardless of 3.

Take T₀=1024. In descending order of the odd primes q≤T₀ with q≠5 and q≠4 modulo 5, define C(q) as the product of (q+1)/q and the maximum of the following candidates.

- C(p) for every eligible prime p≤T₀ with q dividing p+1.
- (p₀+1)/(p₀−1), where p₀ is the least integer of the form 2kq−1 greater than T₀. It need not be prime.

The second candidate bounds *any length* of the branch beyond the cutoff by the telescoping inequality already proved. All finite candidates are at larger primes, so descending induction is valid. For any Mersenne leaf above T₀ write p=2^h−1 with h≥11. Its complete chain costs at most (1−2^(1−h))⁻¹. The product over all h≥11 is bounded by (1−2^(2−11))⁻¹, since a product of factors 1−x for nonnegative x is at least 1−Σx if the sum is less than one. The eligible Mersenne leaves at most T₀ are 3,7,31,127. Exact rational recurrence gives

$$ {512\over511}\,C(3)C(7)C(31)C(127)
    ={137438953472\over69103758955}<2. $$

The [replay](verify_supply.py) evaluates this finite expression using trial division and rational arithmetic. The product of new vertex abundances is less than 2. As A′/A<2, D′/D≥1 and B′₅=B₅, the exact identity yields 2^(d₂−d′₂)<2. This proves the binary assertion for all cases.

The [supply experiment](SUPPLY_EXPERIMENT.md) applies the theorem to a closed example with d₂=803 and checks comparisons on a finite rectangle. These one-coordinate obstructions do not bound simultaneous growth of a and e.
