# Explicit bounded-aspect interval union for all true critical floors up to c=12L

30 December 2026 JST. Domain synthesis, no new rank or Lean test. Over C assume a≥100000, a≤b≤400a and L=a+b−2. For every integer c with L<c≤12L in strict balanced H3, the true r=floor(abc/(L+c)) affine tangent rank is r(L+c), by the separately proved and mathematically audited component theorems listed below. This is arbitrary first axis above the stated uniform threshold, not an inference from checks at a list of values. It does not assert all dimensions above it, especially c>12L, nor does it claim an arbitrary-factor AOP proof.

## 1. The short and middle subintervals

Write t=c−L. For t=1,2,3 use AOP-Arbitrary-MinAxis-Signed-Gaps-1-2-3-Same-Receiver-Half-Packet-V3-20261230.md (byte hash 5c019df74fd5ec21ce321ce946de453db4151df3a7ea6107ecd95d6b75ea7866), independent PASS with the same-receiver half-packet joint raw specialization. For t=4,5,6 use AOP-Arbitrary-MinAxis-Signed-Gaps-4-5-6-Odd-Overflow-Macros-V2-20261230.md (b02654bab84e19e4c3eea7cbfa2408110b4e74697a5ede556217b2d42230329e), independent PASS. For t=7,8,9 use the corrected e_g≥a+2 slot bound of AOP-Arbitrary-MinAxis-Signed-Gaps-7-8-9-Actual-Overflow-V3-20261230.md; the independent audit of its proof explicitly uses that correct inequality and the actual d3 overflow. Its separate t9 lemma holds from a≥200.

For 10≤t≤20√b use AOP-Arbitrary-MinAxis-Signed-Hall-Sqrt-ab-20261230.md (b85bd85f93f3bef7393228ea8f3a0d35d2b87a0ff6fc1184b29e3caba3d1ea68), independent PASS: a≥88 and t≤20√b≤√(ab). For 20√b≤t≤L−5√b use the first band of AOP-Arbitrary-MinAxis-Signed-Braid-Bounded-Aspect-V2-20261230.md (13e50a610db152b6ccc53e67bac3b01c7ea85c0ccee5fa61138ff982daa9da24), independent PASS; b≥4000, and (12/5)√b≤48√a≤a−3. These intervals overlap exactly at their real cutpoints without leaving any integer between them. The upper end translates to c≤2L−5√b.

## 2. True positive-budget applicability for the central continuation

For 2L−5√b≤c≤12L use AOP-Arbitrary-MinAxis-Signed-Central-Canonical-Positive-V3-20261230.md (2bbcf18e1911119df6cdc19b32c1559ac8df9d9fdc55be650ce9a1e0b71277e3), independent PASS. Here is the complete exact verification of its sufficient domain. Define E=ab−r=ceil(abL/(L+c)), f(j)=j(L−j+1), and f(s)≤E<f(s+1) at the canonical index. The upper width endpoint implies E≥ab/13, so
  s+1>ab/(13L),  s≥(99/100)ab/(13L)≥(99/100)a/26>100,
using L≤2b and a≥100000. Write X=b/a∈[1,400]. Then
  L/s² ≤ 169(1+X)³/[.99² a X²]
        ≤ 169·401³/[.99²·100000·400²] < .695 < .7.
The maximum used in the middle inequality is at X=400: the function (1+X)³/X² decreases from 1 to 2 and increases thereafter, and its value at 1 is 8 versus more than 400 at 400. This is exact rational arithmetic. Thus L≤.7s², which supplies the V3 d and c inequalities: d=E−f(s)<L−2s≤.7s² and, once a≥3s+1, the genuine E−1 ceiling inequality gives c/L<.4L/s≤.28s<.3s.

For the a≥3s+1 inequality, note 5√b≤.016 L and hence
  E<abL/(3L−5√b)+1
    =ab/3 +5ab√b/[3(3L−5√b)]+1
    <ab/3 +.56 a√b+1 < f(a/3).
For the last strict inequality use .56√b≤11.2√a≤a/20 for a≥100000 and f(a/3)−ab/3=2a²/9−a/3. The canonical f is increasing throughout the relevant index range, so s<a/3. This also makes E<L+c irrelevant to rounding; all uses of E are exact true-floor complementary ceilings. Finally E≤sL follows from d≤.7s²<s(s−1). Therefore all hypotheses of signed positive V3 hold and its true scalar-probe comparison completes this entire upper interval.

With the separate archived genuine V24 mathematical ceiling at those formats, this critical-floor coverage establishes **all secant ranks** in the listed interval by taking subsets below the floor and padding above the ceiling. This does not imply that the former H3 Lean project, the general three-factor residual above 12L, or arbitrary-factor AOP has been formally closed.
