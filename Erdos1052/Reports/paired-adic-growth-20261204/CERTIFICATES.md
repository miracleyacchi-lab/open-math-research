# Finite digit certificates for the exceptional prime exponent

Assume the exact odd-e H2 balance, with s = q prime in the classes 67 and 3649 modulo 5000. For each row below, every such solution with M₂ ≤ Cq satisfies q ≤ U(C). The bounds concern the exponent q and allow arbitrary e and M₅ consistent with H2.

## Packet inputs

For odd f put χ(f) = (−1)^((f²−1)/8). Define

~~~
N(f) = 2^f − χ(f) 2^((f+1)/2) + 1,
S(f) = 2^f + χ(f) 2^((f+1)/2) + 1.
~~~

Here S(f) denotes the signed factor called C_f in the preceding reports. For an exceptional prime q the two ordinary root products are N(q) and D(q) = S(q)/5. The latter is −1 modulo 5 and contains an internal root with child product at least 7. The former contains a root p* with five-weight w* = 0. Each root has p = 2·5^w J − 1, where w ≥ 0 is even, 5^w J ≥ 6q+1 and 5^w J ≡ 1 modulo 6q. Consequently

~~~
J* = 1+6qk,     p* = 1+12qk,     k ≥ 1,     M₂ ≥ 7(1+6qk).
~~~

These properties, including disjointness of child supplies, are shown in the [squarefree signed packet report](../squarefree-signed-20261204/README.md) and [mixed-sign report](../mixed-sign-pairs-20261204/README.md). In particular M₂ ≤ Cq gives 42k < C, so 1 ≤ k ≤ K = floor((C−1)/42).

## Coupled congruences

Fix r = q mod 8 in {1,3} and let σ = (−1)^t where t counts all roots of N(q) except p*. If all roots across both packets other than p* have w ≥ h ≥ 1, each is −1 modulo 5^h. The sign of D(q) is fixed modulo 5. The two congruences are therefore

~~~
S(q) ≡ −5   (mod 5^(h+1)),
1+12qk ≡ σ N(q)   (mod 5^h).
~~~

For fixed r the first congruence gives one class q_h modulo 8·5^h. To see this directly put y = 2^((f+1)/2), χ = χ(r), and F(y) = y²+2χy+12 = 2(S(f)+5). At level zero f = r satisfies F(y) ≡ 0 modulo 5. Write m = 5^(h−1). Moving f by 8mj multiplies y by 16^(mj) ≡ 1+15mj modulo 25m. The first new base-5 digit of F hence changes by 6y(y+χ)j modulo 5, in units of 5m. This derivative is a unit since y is a unit and (y+χ)² ≡ −11 modulo 5. The resulting classes are unique and compatible across all levels. At h = 1 the two classes q₁ are respectively 9 and 27 modulo 40, so all q_h are five-units.

For this class the second congruence fixes the compatible residue

~~~
a_h ≡ (σ N(q_h) − 1)/(12q_h)   (mod 5^h).
~~~

If k first fails this congruence at level h for its actual pair (r,σ), at least one root other than p* has w < h. Such a root has even w ≤ b = 2 floor((h−1)/2). Its child product J satisfies

~~~
Cq ≥ M₂ ≥ (1+6qk)J ≥ (1+6qk)(1+6q)/5^w > 36q²k/5^w.
~~~

For an integer C, this gives the exact rounded bound q ≤ floor((C·5^b−1)/(36k)).

## Covering every multiplier

Take a₀ = 0 modulo 1. At level h the newly rejected multipliers are precisely the positive k ≤ K in class a_(h−1) modulo 5^(h−1) and outside class a_h modulo 5^h. The largest upper bound within this group occurs at its least k. Start with the least positive representative of a_(h−1), using 5^(h−1) for residue zero. Add 5^(h−1) once exactly when this representative is still compatible with a_h. When the least positive compatible representative exceeds K, every multiplier in the interval has a rejected digit for that branch. Maximize over the four pairs (r,σ).

The witness (r, σ, h, k, b) records which group attains the largest relaxed bound. It need not yield a prime exponent or an actual solution. The depth in the last column is the largest digit level needed to cover all multipliers. Every displayed computation reaches exhaustion without any prescribed cutoff. The nonintersection proved in the [main report](README.md) gives termination for every integer C ≥ 1. The first row excludes every exceptional prime exponent having M₂ ≤ 100q.

| Budget C | U(C) | Maximizing (r, σ, h, k, b) | Maximum depth |
|---:|---:|---|---:|
| 100 | 2 | (1, 1, 1, 1, 0) | 2 |
| 1000 | 1736 | (1, 1, 5, 10, 4) | 5 |
| 10000 | 17361 | (1, 1, 5, 10, 4) | 5 |
| 10^6 | 1736111 | (1, 1, 5, 10, 4) | 8 |
| 10^9 | 1736111111 | (1, 1, 5, 10, 4) | 12 |
| 10^12 | 3154601186606 | (1, 1, 15, 53744385, 14) | 16 |
| 10^18 | 7724466192441037653 | (1, -1, 25, 214342911969036, 24) | 26 |
| 10^30 | 7724466192441037653535854116239 | (1, -1, 25, 214342911969036, 24) | 41 |
| 10^100 | 161264096834451301605278221105664636164383179548420261860827219616024628306066554523514782274186335932 | (3, -1, 143, 3089586980378120270327488064488065973663555326999306973122999538398318874000763852753416730746109, 142) | 143 |

## Reproduction

Run **python3 verify_digits.py** from this directory. The script checks the first congruence by direct enumeration of five digits and by the derivative formula for F. It checks the second using N(q) = S(q) − 2χy. It also exhausts the original representative and multiplier congruences up to depth three, and compares the compressed interval maximum with the explicit rejection of every multiplier for each tabulated C ≤ 10^6. For all five known unitary perfect numbers it verifies the listed prime-power factorization and the identity σ*(n) = 2n. Their respective powers of 5 have exponents 0, 1, 1, 1, and 4, all outside the H2 range.

[Exact integer verifier](verify_digits.py), Python standard library. SHA-256 is 1b733ebe276a0b19f2c7917ff897147bc4086763776accbfd8775f0f5f53c2cc.

## Why the 10,000 slope holds for every s

Assume M₂ ≤ 10,000s. The inherited, independently replayed M₂ > 10⁸ forces s > 10,000. Then M₂ > s² excludes every composite s and every nonexceptional prime. Write s = q in the two remaining prime classes. The packet inequalities give 1 ≤ k ≤ 238 and 5ʷ > 36q/10,000 for each root except the distinguished one.

For q ≥ 173,612 this forces w ≥ 5. The two necessary congruences reduce to a test modulo 3,125 for D(q) and both choices of sign for N(q). The entire test is periodic in q modulo 25,000. In particular 2^12500 ≡ 1 modulo 15,625, which handles the half exponent and retains one extra power of 5 for division by 5. All ten representatives of the two exceptional classes modulo 25,000 fail for every k from 1 through 238.

For 10,000 < q ≤ 173,611 the same inequality yields w ≥ 3, and w ≥ 4 whenever 125·10,000 ≤ 36q. Test the corresponding precision and the necessary divisibility 1+12kq ∣ N(q). Exactly 65 indices occur, including composites. Among the 67 triples (q,k,sign) surviving the two congruences, the indicated division has a nonzero remainder in every case. Together these arguments give M₂ > 10,000s for every odd-e H2 solution. This finite proof is independent of the transcendence theorem used for the power estimate.

The standard-library Lean file proves the arithmetic exclusions in both intervals and the periodic reduction for unbounded q. The implications from unitary perfection and the full packet structure to the input tests remain mathematical proofs. [Python sweep](verify_uniform_slope.py) · [Lean certificate](DigitCertificate.lean) · [division-free arithmetic inequalities](PacketBounds.lean).
