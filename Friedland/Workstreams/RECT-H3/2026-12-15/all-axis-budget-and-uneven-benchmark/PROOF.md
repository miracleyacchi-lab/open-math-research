# All-axis corollary and a genuinely uneven benchmark

This is an application of [Fourier matching](../fourier-matching-with-overlap/PROOF.md), not a general proof of [RECT-H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3).

In strict H3, for **every** permutation (A,B,C) with B≤C, one has C<(A−1)(B−1). The two choices with C=c inherit the hypothesis. With A=c, B=a, C=b, the bound follows from c>b and a≥4. Thus §4 of the cited Fourier argument applies to all three choices of A, not only the short choices stated there: the same monotonicity gives r≤(A−1)(B−1)+1 and for K=floor(r/A) it gives B−K≥2, q≤A−1 when needed. All other uses only require B≤C. Consequently
```
r + floor(r/A)(B+C−2) ≥ BC
```
for **any one** of the three A implies the full fixed-grid conclusion. In particular **all strict H3 triples with critical r divisible by at least one of a,b,c are proved**, without a separate size bound. Indeed substituting K=r/A makes this exactly the critical dimension inequality divided by A.

## Uneven-budget benchmark, not a counterexample

For every integer t≥4 with t≡1 (mod 3), set
```
(a,b,c) = (t,(t+1)^2,2t^2+1),
r = (t+1)(2t^2+1)/3.
```
The dimensions are strict H3: a≤b<c and c<(a−1)(b−1) for t≥4. Also a+b+c−2=3t(t+1), so the critical count is perfect. The count r is integral since c≡0 mod 3; r/c=(t+1)/3 is not an integer. Because c≡1 mod t and gcd(t,3)=1, r is not divisible by a. Because c≡3 mod(t+1) and gcd(t+1,3)=1, c/3 is 1 mod(t+1), so r is not divisible by b. Therefore the equal-count corollary misses the entire family in all three orders (exact budgets cannot tolerate rounding down).

Disjoint independently marked blocks cannot bypass this particular benchmark either. At a perfect count such a block must have exactly the global mark/width ratio r/A. Along c the reduced numerator t+1 exceeds a. Along either shorter axis the reduced denominator is at least two, and twice r/A exceeds the smaller of the other dimensions: both inequalities are equivalent to 2c>3t(t+1). This violates the independent-mark count, not the conjecture. In the displayed order p=ab−r−(a+b−2)≥b for t≥7 since 3(p−b)=t³−2t²−13t−1. This excludes that order from the tilted missing-grid criterion. There is no assertion that independent marks are necessary or that this family is outside every existing proof.

No formal submission or Lean verification.
