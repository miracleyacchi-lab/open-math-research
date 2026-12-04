# Joint supply on 2,700 certified numerical candidates

For a=v₂(N) and e=v₅(N), expand each distinct ordinary prime (different from 2 and 5) reached from 2^a+1 and 5^e+1 once. The total supplies B₂ and B₅ include all source and p+1 valuations. We compare the exact fractions x=B₅/e and y=B₂/(a+1). Among 2,700 certified pairs, 32 have x≥1. The largest y among them is 30/89, at (978,46), with B₂=330 and B₅=48. The proper odd-index hits and the even-index hits include examples beyond the previously studied (1122,43).

| Five-exponent branch | Pairs | B₅≥e | B₅=e | Largest B₂/(a+1) when B₅≥e |
|---|---:|---:|---:|---:|
| Odd e, stricter binary-index filters | 360 | 15 | 0 | 84/253 at (758,43) |
| Even e, all allowed binary indices | 2,340 | 17 | 3 | 30/89 at (978,46) |
| Of the even-e rows, only odd a | 744 | 1 | 1 | 265/788 at (787,46) |

The exact five-budget equalities occur at (787,46), (834,46) and (1122,52). The first pair has a *prime odd* binary exponent and supplies (B₂,B₅)=(265,46). All 32 five-sufficient pairs have a binary supply below its target. These are numerical source closures. None satisfies the simultaneous unitary-perfect equations.

## Coverage

The exhaustive base includes every a≤396 satisfying the [literal binary exponent filters](../../Research/legacy/phase9/target_H2.txt) and every admissible e from 41 to 100. For odd e apply the additional necessary condition a=2s with odd s>3, 5∤s, 9∤s and all prime factors of s congruent to 1 or 3 modulo 8. Do not impose this extra condition for even e. The 144 binary inputs in the exhaustive base yield 1,890 pairs after the parity filters. None has B₅≥e.

The extended sample adds 51 completely factored binary indices, bringing the total to 195. The verified index list is contained in the certificate. The 18 five exponents are 43,44,46,52,58,61,62,67,68,73,74,76,79,82,86,92,94,97. Beyond the exhaustive base, scans prioritized admissible odd s≤500, odd composite a, and binary exponents with available source factorizations. Ninety-three attempted binary indices beyond the base retained an unfactored ordinary descendant within the computational time limits. They are listed by the verifier and excluded from all counts. No extremum in the extended sample is claimed over its unexamined or unfinished indices.

## The verified boundary

A point is dominated if another pair has both ratios at least as large and at least one strictly larger. The [complete Pareto tables](pareto.csv) give all nondominated rational pairs independently for each branch, including rows with x<1. Among the rows with B₅≥e, their (a,e,B₂,B₅) entries are as follows.

| Branch | Nondominated entries with B₅≥e |
|---|---|
| Odd e | (982,43,308,58), (786,43,252,54), (902,43,292,52), (978,43,319,50), (642,43,211,45), (758,43,252,44) |
| Even e | (982,44,322,53), (786,46,261,52), (978,46,330,48) |
| Even e, odd a only | (787,46,265,46) |

## An odd binary exponent and even five exponent with unbounded M₂

Fix e=46 and a=787·151^j. At j=0 the binary deficit is 523. At every j≥1, B₅≥60 and the binary deficit is at least 625+j, while M₂/a^d tends to infinity for every fixed positive d. Here M₂ is the product of the ordinary parts of p+1 over the distinct ordinary primes p dividing the binary source itself, including multiplicities within each p+1.

To check the first enlargement, 2^787+1 and 2^151+1 have gcd 3 by the standard common-divisor formula for odd coprime exponents. Both divide the enlarged binary source. Their least common multiple therefore divides it, so (2^151+1)/3 divides the enlarged-to-old binary source quotient. Relative to the old union at (787,46), the 151 source introduces 19 distinct ordinary labels. Let Iₚ be the sum of vₚ((2^151+1)/3) and the valuations vₚ(z+1) over those 19 new labels. The [verifier](verify_joint_grid.py) calculates I₅=14. For the ordinary p let hₚ=Iₚ−1 if p is among the new 19, and hₚ=Iₚ otherwise. All hₚ≥0. Their sum is 25 and their excess product is

$$ P_0=\prod p^{h_p}=2368636528707116386986267. $$

Extra ordinary labels beyond these 19 have at least one incoming occurrence, so ΔE≥25 and D′/D≥P₀·3^(ΔE−25). Here E is total ordinary excess and D its multiplicative product. The original odd binary source reaches 3. Thus A′/A<(55/32)(4/3)^ΔE by the [nested-closure bound](../supply-and-anchors-20261204/DIVISIBILITY.md), where A is the abundance. Combining the exact balance with ΔB₅≥14 gives

$$ 2^{d'_2-523}>
 {32\over55}\,5^{14} P_0(3/4)^{25}>2^{102}. $$

This proves d′₂≥626 throughout j≥1. The [strict-growth theorem](STRICT_GROWTH.md) adds an extra unit on every following 151-multiplication, giving the stated 625+j. Numerical H2 filters persist because 151≡1 modulo 6 and neither 5 nor 7 divides the binary exponents.

For i=1,…,j use the integer Cᵢ=(2^(151^i)+1)/(2^(151^(i−1))+1). Modulo 5 its numerator and denominator alternate between 3 and 4, so Cᵢ is 2 or 3 modulo 5. It has a prime divisor pᵢ outside the two classes ±1 modulo 5. The argument for the small primitive packet in [the strict-growth proof](STRICT_GROWTH.md) gives order 2·151^i; 151 itself cannot divide this source as 151^i≡1 modulo 150. The pᵢ are distinct, and all divide 2^a+1. At every odd binary index any root p congruent to 3 modulo 4 must be 3 modulo 8: if it were 7 modulo 8, 2 would be a quadratic residue and its order would be odd, contradicting 2^a≡−1. For p≡1 modulo 4, v₂(p+1)=1 directly. Thus v₂(pᵢ+1)≤2. Its 5-adic valuation is zero, so its ordinary part is at least (151^i+1)/2. Their product grows faster than any fixed power of a.

A separate one-root certificate works with e=44. The integer p=276·5^64−1=149619899802999611893028486520051956176757812499 is prime. For A=11(p−1)/2, the congruence 2^A≡−1 modulo p follows from p≡11 modulo 24 and is also verified directly. The pair has odd A passing the binary filters. Its B₅ is at least 68, comprising 64 units from p+1 and four from the old five-source labels, which exclude p. Its full binary closure is not needed for this lower bound.

## Certificate and reproduction

Run `python verify_joint_grid.py` in this directory. It compares the checked-in Pareto CSV against its recomputation, checks the ordinary source products, and independently tests dominance and coverage for each finite frontier. All arithmetic in the replay uses Python's standard library. It checks the five known unitary-perfect controls through the preceding certificate. [Verifier](verify_joint_grid.py) · [Compressed factor and primality data](joint_certificates.json.gz)

Binary source factors were located using the Cunningham project tables, then checked by multiplication and recursive primality proofs. The [earlier source certificate](../supply-and-anchors-20261204/SUPPLY_EXPERIMENT.md) is reused. The extension adds 3,738 new complete factorizations, 6,626 Pocklington certificates and 514 elliptic-curve certificates. The largest prime with an elliptic certificate has 380 bits. PARI generated the point data; the replay verifies it independently. The Pocklington test is the same as in the earlier report. [Cunningham data snapshot](https://github.com/postvakje/Reformatted-Cunningham-Project-tables/tree/dff2e282ff15399b16b4fb840a410aa2a37076b7)

For the elliptic certificate at N, the verifier reconstructs the short Weierstrass curve through its affine point, and checks its discriminant is coprime to N. With m=N+1−t and q=m/s certified prime, it checks Q=sP is affine and qQ is the point at infinity. All finite slopes use invertible denominators, so these operations descend modulo every prime r dividing N and Q has exact order q there. The certificate checks q>(N^(1/4)+1)^2 by two squared integer comparisons with the required sign. If r≤√N, Hasse's bound on the order of the elliptic curve modulo r contradicts that inequality. Recursive chains terminate at proven small primes. [PARI certificate format and criterion](https://pari.math.u-bordeaux.fr/dochtml/html/Arithmetic_functions.html#primecert)
