# A weak-budget test uniform in the repeated odd prime

Fix any odd prime ℓ and any positive integers a,e. Let U be the closure of the ordinary prime divisors of 2^a+1 and ℓ^e+1 under prime factors of p+1, expanding each distinct prime once. Here ordinary means different from 2 and ℓ. Let B₂ and Bℓ be the total supplies of 2 and ℓ from those two sources and all expanded vertices, counted with their valuations. Then

$$ B_2\ge a+1,\quad B_\ell\ge e
  \quad\Longleftrightarrow\quad
  2^a\ell^e\prod_{p\in U}p\ \text{is unitary perfect}. $$

Every unitary perfect number admitting these two distinguished prime powers and having every other prime to exponent one arises in this way. The [fixed-prime proof](PSEUDOFOREST_BALANCE.md) proves the uniqueness assertion by following larger suppliers; the same argument works for each ℓ. The [endpoint proof](ONE_SOURCE.md) covers all a ≤ 4 by a bound on the number of odd prime factors, and all e = 1 by a one-source closure. The fixed-prime proof handles ℓ = 5 for arbitrary exponents. It therefore suffices below to handle a ≥ 5, e ≥ 2 and ℓ different from 5. No upper bound on the varying prime ℓ, the exponents or the size of U follows from this characterization alone.

## Uniform estimates

Carry over E, D and A from the fixed-prime proof, with 5 replaced everywhere by ℓ. Thus D ≥ 3^E and

$$ 2^{B_2-a-1}\ell^{B_\ell-e}D=A/2. $$

Set S=Σ over p in U of 1/p and L equal to an upper bound for the reciprocal sum over possible prime leaves 2^h ℓ^w−1. Designate one child q of each internal vertex, and retain its smallest assigned parent as the first parent for each q with an assignment. Each additional parent contributes at most 1/11: the only potentially internal prime below 11 is 5 or 7, and 7+1=8 has no ordinary factor. A parent 5 can only designate 3 and is then first. The total number of additional parents is at most E. The usual first-parent baseline is 7/(13q) for q≥7, with specified corrections below.

**Case ℓ=3.** Check by trial division the numbers 2^h 3^w−1 for 1 ≤ h ≤ 10, 0 ≤ w ≤ 6, omitting 3. Add the following upper bounds for the two geometric tails, allowing double counting:

$$ \frac{2048}{2047}\frac{3}{2\cdot1024}
 + \frac{4374}{4373}\frac{1}{2\cdot729}. $$

This gives L < 6574/10000. There is no ordinary child 3. The smallest ordinary prime parent of 5 is at least 19 (2·5−1=9 is composite); that of 11 is at least 43 (2·11−1=21 is composite). For each of 5 and 11 that occurs in U, use the corresponding improved first-parent baseline, with zero contribution also allowed. When absent from U, subtract 1/5 or 1/11 from the leaf sum, since 5 and 11 are both possible prime leaves for this ℓ. These savings apply simultaneously, giving

$$ S \le \frac{13}{6}\left(
     \frac{6574}{10000}-\left(\frac7{65}-\frac1{19}\right)
     -\left(\frac7{143}-\frac1{43}\right)+\frac{E}{11}\right)
   <\frac54+\frac{13E}{66}. $$

At E=0 the resulting upper bound for A/2 is at most (55/96)exp(5/4) < 2, since the two sources contribute at most (33/32)(10/9)/2=55/96. The strict final inequality can be checked by summing exp(5/4) to degree 8 and bounding the tail by its first term divided by 1−(5/4)/10. For E ≥ 1 the same upper bound increases by at most exp(13/66)<5/4 per extra occurrence. Hence A/2 < 2(5/4)^E < 3^E ≤ D.

**Case ℓ≥7.** The contribution with w=0 is less than 525/1000, including every Mersenne prime: up to h=7 only 3,7,31,127 occur, and the tail is bounded by (256/255)/128. For ℓ≥11 and w≥1, use (2^hℓ^w−1)⁻¹ ≤ (22/21)2⁻ʰℓ⁻ʷ and sum to obtain at most (22/21)/10. For ℓ=7, omit 1/7 from the Mersenne sum because the exceptional prime is not ordinary, then add a positive-w upper bound of (14/13)/6. In all cases L < 630/1000.

If 3 is absent from U, remove 1/3 from L. If 3 is present and 5 is absent, the smallest ordinary parent of 3 is at least 11, saving 7/39−1/11. If both are present, the first-parent contribution for 3 can increase by 1/5−7/39. The contribution for 5 saves at least 7/65−1/19, as its first prime parent must be at least 19. The net saving in this last case is greater than 34/1000. The preceding cases give larger savings. When 3 is absent, 5, if present, has parent contribution bounded by its baseline since 1/19<7/65. Therefore

$$ S\le\frac{13}{6}\left(\frac{630-34}{1000}+\frac{E}{11}\right)
     <\frac{13}{10}+\frac{13E}{66}. $$

The source factor is at most (33/32)(50/49)/2. Multiplying by exp(13/10) gives less than 2, again by the same degree-8 bound or exact arithmetic in the [verifier](replay.py). As above A/2<D for every E≥1.

In both cases simultaneous weak sufficiency rules out any E≥1. At E=0 the positive integer A/2 is less than 2, thus equals 1. Both valuations are then exact, and every ordinary valuation is exact by E=0. The converse follows immediately from the prime-power formula for the unitary divisor sum. This completes the proof uniformly in ℓ.


As positive controls, [replay.py](replay.py) reconstructs every admissible choice of distinguished prime on all five known unitary perfect numbers. The choices are ℓ=3 for 6, ℓ=3 or 5 for 60, ℓ=3 for 90, ℓ=3,5,7 or 13 for 87360, and ℓ=5 for 146361946186458562560000. In all nine cases both valuations and every ordinary multiplicity are exact.
