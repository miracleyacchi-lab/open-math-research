# Monotonicity of each valuation deficit on odd multiples

For positive integers a,e let U(a,e) be the set of primes other than 2 and 5 reached from 2^a+1 and 5^e+1 by repeatedly taking ordinary prime divisors of p+1. Each distinct ordinary label is expanded once. Put T=(2^a+1)(5^e+1)∏(p+1), with the product over U. Define

$$ B_2=v_2(T),\quad B_5=v_5(T),\quad d_2=a+1-B_2,\quad d_5=e-B_5. $$

**Theorem.** For all positive a,e and odd positive integers u,v,

$$ d_2(ua,e)\ge d_2(a,e),\qquad d_5(a,ve)\ge d_5(a,e). $$

The second inequality is strict when v>1. The first is strict if B₅ or the excess ordinary multiplicity increases. The other budget moves oppositely along each coordinate: B₅(ua,e)≥B₅(a,e) and B₂(a,ve)≥B₂(a,e). In particular, a positive deficit excludes every odd multiple along that coordinate from unitary perfection. The theorem uses both actual sources, allows ordinary collisions, and applies to both parities of e.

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

With e fixed, (1) yields

$$ 2^{d'_2-d_2}>C^{-1}5^{B'_5-B_5}(9/4)^{\Delta E}. \tag{2} $$

This implies d′₂≥d₂ whenever C<2, or whenever either ΔE or B′₅−B₅ is positive. For instance C<2 always holds for odd e, since 3 divides 5^e+1. If 3 already occurs and ΔE≥1 then d′₂≥d₂+1. Likewise if B′₅−B₅ is positive then (2) quantifies how much the competing deficit must increase.

## The extension with zero additional five supply

Suppose that e is fixed and B′₅=B₅. Every new prime p has 5∤p+1, as its valuation contribution would otherwise increase B₅. Thus all new labels avoid the residue 4 modulo 5, and each new true leaf is a Mersenne prime. Chains beginning at cut parents retain their earlier factor 4/3 per cut. The following finite chain bound for all remaining chains applies regardless of 3.

Take T₀=1024. In descending order of the odd primes q≤T₀ with q≠5 and q≠4 modulo 5, define C(q) as the product of (q+1)/q and the maximum of the following candidates.

- C(p) for every eligible prime p≤T₀ with q dividing p+1.
- (p₀+1)/(p₀−1), where p₀ is the least integer of the form 2kq−1 greater than T₀. It need not be prime.

The second candidate bounds *any length* of the branch beyond the cutoff by the telescoping inequality already proved. All finite candidates are at larger primes, so descending induction is valid. For any Mersenne leaf above T₀ write p=2^h−1 with h≥11. Its complete chain costs at most (1−2^(1−h))⁻¹. The product over all h≥11 is bounded by (1−2^(2−11))⁻¹, since a product of factors 1−x for nonnegative x is at least 1−Σx if the sum is less than one. The eligible Mersenne leaves at most T₀ are 3,7,31,127. Exact rational recurrence gives

$$ {512\over511}\,C(3)C(7)C(31)C(127)
    ={137438953472\over69103758955}<2. $$

The four separate recurrence values are as follows. The final entry of each path denotes the unrestricted integer tail threshold p₀, for which primality is unnecessary.

| Leaf | C(q) | Maximizing recurrence path |
|---:|---:|---|
| 3 | 256/171 | 3, 11, 43, 257, 1027 |
| 7 | 96/77 | 7, 13, 103, 617, 1233 |
| 31 | 1024/973 | 31, 61, 487, 1947 |
| 127 | 96/95 | 127, 761, 1521 |

The [replay](verify_supply.py) evaluates this finite expression using trial division and rational arithmetic. With B′₅=B₅ this improves C in (2) to 137438953472/69103758955<2 even if there are cuts. Thus d′₂≥d₂, strictly if ΔE≥1. With B′₅>B₅, (2) already gives a strict increase since 5>11/4. This proves all binary assertions. Equality on a proper odd-multiple step can occur: with e=4 at a=2 and a=6, the dyadic deficits both equal −4.

## Strict growth at a varying odd prime

With a fixed and e′>e, put t=|U′∖U|. Each new odd vertex supplies at least one binary unit, so ΔB₂≥t. Each contributes at most 4/3 to the ordinary abundance; the five-source abundance factor strictly decreases. Hence A′/A<(4/3)^t. The exact identity gives

$$ 5^{d'_5-d_5}=2^{B'_2-B_2}(D'/D)/(A'/A)>(3/2)^t3^{\Delta E}. $$

In particular d′₅≥d₅+1, even if t=0. Writing e=2^k b with b odd, enlarge the exponent from 2^k to e by multiplying by each prime factor of b in turn, with multiplicity. Then d₅(a,e)≥d₅(a,2^k)+Ω(b), where Ω counts prime factors with multiplicity. For any actual solution at this a the necessary bound is Ω(b)≤B₅(a,2^k)−2^k. No two zeros of d₅ occur on the same proper odd-divisibility chain for fixed a.

This last argument works with any fixed finite set H of distinguished odd primes. Keep the binary exponent fixed, multiply some exponents eᵣ by odd positive integers, increasing at least one, and keep the other odd exponents in H fixed. Form the deterministic closure with all primes outside {2}∪H ordinary and every ordinary exponent one. Write dᵣ=eᵣ−Bᵣ for the hub deficits. The same exact factorization now yields

$$ \prod_{r\in H}r^{d'_r-d_r}> (3/2)^t3^{\Delta E}. $$

When only one odd exponent varies, the other distinguished-prime supplies cannot decrease, because source divisibility persists. The varying prime's own deficit therefore strictly increases by at least one. This gives the same Ω bound at any single distinguished odd prime with all other exponents held fixed.

The [supply experiment](SUPPLY_EXPERIMENT.md) applies the theorem to a closed example with d₂=803 and checks comparisons on a finite rectangle. These one-coordinate obstructions do not bound simultaneous growth of a and e.

## Binary growth with arbitrarily many fixed distinguished odd prime powers

Let H be any fixed finite set of distinguished odd primes, with all their exponents held fixed. Suppose 3 or 5 is already in H or in the old ordinary closure. Then d₂ cannot decrease when a is replaced by an odd multiple ua. In particular this holds for every H and every a not divisible by 4: when a is odd, 3 divides 2^a+1, and when a≡2 modulo 4, 5 divides 2^a+1. The prime condition can also be checked directly in other cases. If the relevant small prime already belongs to the old closure, designate it with fixed exponent one. The new construction then expands its p+1 as a source. In both the old and enlarged configurations the original U contained it; promotion therefore leaves both actual integers T and both binary deficits unchanged. We can assume the small prime is distinguished.

In the enlarged closure call a new p charged if p+1 has a distinguished odd divisor, and put W(p) equal to the entire factor of p+1 supported on H. Treat every charged p as the start of a separate ascending chain, making no downward assignment from it. For an uncharged new p assign one ordinary child whenever available. As before, cutting assignments to old primes and cutting extra parents of new children costs at most ΔE cuts. The chain starts are now true uncharged leaves, charged vertices, and the cut parents. Every charged or cut prime is at least 5, since 3+1 has neither an ordinary nor a distinguished odd factor. Its whole chain costs at most 3/2. When there are j charged primes, the ratio of the distinguished valuation factors includes at least the product of their W(p), hence is at least 3^j. Independently D′/D≥3^ΔE absorbs the cut factors.

All true uncharged leaves are Mersenne primes. Any chain starting at such a leaf contains only uncharged vertices, as a charged vertex had no downward assignment. If 5 is distinguished, all its labels avoid 4 modulo 5 and exclude 5. The previous rational recurrence bounds the product over these chains by the constant less than 2. If 3 is distinguished, every such leaf has the form 2^h−1 with h an odd integer at least 3 (a composite h gives a composite 2^h−1). With no other restrictions on the nodes, the product of their telescoping chain bounds is at most

$$ \left(1-\sum_{i\ge1}4^{-i}\right)^{-1}=3/2. $$

Write C for the applicable constant less than 2. The full abundance ratio is at most C(3/2)^(j+ΔE); the source factor actually decreases when a grows. The distinguished and ordinary valuation products contribute at least 3^(j+ΔE), proving 2^(d′₂−d₂)>1/2. This is the desired monotonicity; it is strict if there is any charged prime or any excess increment. The bound stated here retains the initial 3-or-5 hypothesis. For an actual solution with at most 1013 odd anchors, the independent [missing-prime bound](MISSING_PRIMES.md) guarantees that hypothesis, even when 4 divides a.
