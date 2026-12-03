# Two weak valuation inequalities characterize exact solutions

Let a,e be positive integers. Start with the non-2, non-5 prime factors of the two genuine sources x = 2^a+1 and y = 5^e+1. Repeatedly adjoin every ordinary prime divisor of p+1 whenever p has been adjoined. Each distinct p is expanded exactly once, even when it has several suppliers. This gives a finite set U because each ordinary child q ≤ (p+1)/2 is strictly smaller than p. Let n₀ = 2^a 5^e ∏ over p in U of p.

Define B₂ and B₅ as the valuations at 2 and 5 of the integer T = xy ∏ over p in U of (p+1). These are computable from the two deterministic source closures without making any disjointness assumption.

**Theorem.** The following are equivalent.

1. B₂ ≥ a+1 and B₅ ≥ e.
2. B₂ = a+1, B₅ = e, and each ordinary prime has incoming multiplicity exactly one.
3. The number n₀ is unitary perfect.
4. There exists a unitary perfect n with these exact 2-adic and 5-adic valuations and every other prime divisor occurring exactly once.

The number in statement 4, when it exists, equals n₀. This applies to all a,e ≥ 1. It gives a characterization for each exponent pair and leaves the problem of bounding all pairs open.

## The exact balance identity

Write cₚ = vₚ(T) for each p in U. Define E = Σ(cₚ−1), D = ∏p^(cₚ−1), and

$$ A=(1+2^{-a})(1+5^{-e})\prod_{p\in U}(1+1/p). $$

Every cₚ ≥ 1, hence D ≥ 3^E. Unique factorization gives the identity

$$ 2^{B_2-a-1}5^{B_5-e}D=A/2. \tag{1} $$

For a hypothetical unitary perfect n as in statement 4, the usual valuation equations force all of U to divide n. Conversely each ordinary prime divisor not supplied directly by a source must divide p+1 for a larger ordinary prime divisor p of n. Following larger parents in the finite set ends at a source. This proves uniqueness and the equivalence of 2, 3 and 4. It remains to prove the reverse implication from the weak inequalities.

## Reciprocals at leaves and internal vertices

Put S = Σ over p in U of 1/p. A leaf p, with no ordinary children, must have p = 2^h5^w−1, h ≥ 1 and w ≥ 0. The sum L of reciprocals of *all possible prime leaves*, including primes outside U, is less than 601/1000. For 1 ≤ h ≤ 7 and 0 ≤ w ≤ 3 the ordinary primes obtained are 3, 7, 19, 31, 79, 127, 199, 499 and 1999. Direct trial division checks this list. For h ≥ 8, use 1/(x−1) ≤ (256/255)/x and sum both geometric series. For w ≥ 4 use (1250/1249)/x. Counting their overlap twice gives a safe upper bound

$$ L\le \sum_{\ell\ {\rm listed}}\frac1\ell+
\frac{256}{255}\frac{5}{4\cdot128}+
\frac{1250}{1249}\frac1{500}
=\frac{314325448689162019033}{523049965361660958459}
<\frac{601}{1000}. $$

For each internal p designate any one ordinary child q. For q = 3 the smallest possible ordinary parent is 11, since 5 is excluded. For q ≥ 7, p ≥ 2q−1, hence 1/p ≤ 7/(13q). Charge one parent to each distinct designated child at this latter baseline, with at most 1/11 at q = 3. If 3 belongs to U this saves at least 7/39−1/11 = 38/429 relative to (7/13)S; if no parent designates 3, its entire baseline is saved. If 3 does not belong to U, omit 1/3 from the possible leaf sum, which is a larger saving. Any additional parent assigned to a previously designated q contributes at most 1/11, and there are at most E such extra parents, since assignments into q cannot outnumber c_q. We have proved

$$ S\le \frac{13}{6}\left(\frac{601}{1000}-\frac{38}{429}
                 +\frac{E}{11}\right). \tag{2} $$

For E = 0 its right side is less than 10/9; for E = 1 it is less than 4/3.

## Collision forces strictly negative net supply

Except at a = e = 1, the source factor (1+2^(−a))(1+5^(−e))/2 is at most 39/50. For E ≥ 1, using log(1+1/p) ≤ 1/p, equations (1) and (2) imply

$$ \frac{A}{2}
  < \frac{741}{250}\left(\frac54\right)^{E-1},\qquad
 \frac{2^{a+1}5^e}{2^{B_2}5^{B_5}}
  > \frac{250}{247}\left(\frac{12}{5}\right)^{E-1}>1. \tag{3} $$

Indeed exp(4/3) < 19/5, and increasing E by one multiplies the upper bound by exp(13/66) < 5/4. The last inequality follows by comparison with the geometric series at 1/5. For the first, sum the exponential series through degree 8 and bound its tail by its degree-9 term divided by 1−(4/3)/10. At a=e=1, U={3}, E=1, B₂=3 and B₅=0, so the ratio in (3) is 20/8 and the same lower bound holds. In particular the two weak inequalities in statement 1 force E=0.

## Equality when both budgets are sufficient

For a,e ≥ 2 the source factor is at most 13/20. With E=0, (2) yields S < 10/9, and so A/2 < (13/20)exp(10/9) < 2. Here exp(10/9) < 61/20 follows from the same series and degree-9 tail estimate. Under the weak inequalities, (1) now says A/2 is a positive integer composed of powers of 2 and 5. Thus A/2=1 and both valuations are exact.

For e=1 and a≥4 the source factor is at most 51/80 < 13/20, so the proof again applies. At (a,e)=(2,1) the closure gives 60. At (3,1) the binary source 9 already repeats the prime 3. Finally suppose a=1. The binary source is 3, so its ordinary vertex contributes two powers of 2. The five-source contributes one more. If the two weak inequalities hold, E=0 and the integer A/2 is at least 2 and less than (9/10)exp(10/9)<3, forcing A/2=2 and B₂=3. But (5^e+1)/2 is an odd integer at least 3 coprime to 5; any of its prime factors must differ from 3 when E=0. Its ordinary vertex contributes a further power of 2, a contradiction. This proves the theorem in all cases.

## Relation to a terminal in the directed graph

For any ordinary label z, let W consist of all labels from which z can be reached, including z itself. Let R count the factors from the two sources belonging to W, with multiplicity, and o_W(v) count all outgoing factors in W of a vertex v, with multiplicity. Incoming edges into W come from a source or from within W. Every member of W except z has at least one outgoing edge inside W, while z has none by strict descent. Thus

$$ \sum_{v\in W}(c_v-1)
      = R-1+\sum_{v\in W,\ v\ne z}\bigl(o_W(v)-1\bigr)
      \ge R-1. $$

This counts converging branches without assuming independent paths below a merge. In particular (3) gives a lower bound for the net shortfall whenever multiple source occurrences can reach the same terminal. This graph fact and (1) are verified directly on each finite example described in the [experiment](EXPERIMENT.md).
