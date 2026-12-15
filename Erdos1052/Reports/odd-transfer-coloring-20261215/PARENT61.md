# All-size forced parents 487->61 and 997->499
Continuation of PROOF.md in this directory. Elementary paper proof with exact finite rational certificates, no exponent cutoff and no unconditional bound on a or X. Not Lean checked.

## 1. Simultaneous upward-path cut lemma
In the odd-a H2 setting of PROOF.md, 3 and 313 are actual roots. Let r_1,...,r_k be compulsory prime labels whose complete subtrees are mutually disjoint and disjoint from those of 3 and 313. For any actual forest cut the union of all strict upward paths from r_i to its actual source root, retaining r_i as artificial root. Every vertex off the removed paths retains its complete descendant subtree, because an ordinary prime has a unique supplier. Neither actual root 3,313 nor any selected r_i is removed. The new artificial forest is bounded by C_B(3,313,r_1,...,r_k) from Section 2 of PROOF.md. For a nonempty upward path whose first parent is p, its abundance factor is at most (p+1)/(p-1); this also bounds an empty path by a number greater than 1. Overlap of the removed upward paths merely overcounts abundance when multiplying their separate path caps, so is safe.
For each r_i, min_i is the smallest eligible parent label <=B whose subtree does not contain the fixed actual-root trees 3,313; if none exists use B+1. Then min_i is a lower bound for any actual parent even if it exceeds B. Define T_i=(min_i+1)/(min_i-1). Write D=H2fac*H5fac as in PROOF.md.
 2 <= D*C_B(3,313,r_1,...,r_k)*prod_i T_i.
For a chosen i, set c=D*C_B*prod_{j!=i}T_j. If c<2 then r_i must have an ordinary parent, and the actual parent obeys
 p <= (2+c)/(2-c).
When the right side is below B, the eligible tree table enumerates EVERY possible parent. No assumption on the size of a,e, other parents, or number of vertices is made. All comparisons use rational arithmetic. Filtering a candidate whose proper descendant has a mandatory direct parent not in the candidate subtree is valid by unique ordinary supply.

## 2. Forcing the 61 supplier
At B=1000000 the eligible table has 7399 complete ordinary trees. The X-independent mandatory label 61 (owning 31) has
 D*C_B(3,313,61) < 1.999211,
 hence p<=5064. The entire list is 487,853,1951,3049,4513. 853 supplies 7 already supplied by 13; 4513 supplies 37 already supplied by 73. Thus only 487,1951,3049 remain.

If parent is 3049, use the singleton cut lemma three more times:
 artificial root 3049 -> parent <=29873 -> sole candidate 24391;
 24391 -> parent <=77068 -> sole candidate 48781;
 48781 -> parent <=366875 -> sole candidate 97561.
The complete subtree rooted at 97561 is then compulsory and disjoint from the compulsory 397->199 subtree. Use the simultaneous lemma with both roots, allowing every possible ancestor above 97561 in the upper bound. It gives c<1.999462 for the 397 path, hence a parent <=7420. The only eligible candidate is 5557, which also supplies 7, a second supplier. Contradiction.

If parent is 1951, pair this subtree with each of 103,73,127,397,499 respectively, bounding all possible ancestors of 1951. The simultaneous lemma forces the following parents after exclusion of repeated mandatory suppliers:
 103 <- 823, 73 <- 1459, 127 <- 2539, 397 <- 12703, 499 <- 997.
The six compulsory trees (1951,823,1459,2539,12703,997) are disjoint. The simultaneous lemma with these six roots forces 997<-1993; replace its subtree root by 1993. The same argument then forces 1459<-2917 and 2539<-5077. The final six roots are 1951,823,2917,5077,12703,1993. They are pairwise disjoint. At B=1000000 the cap including all their possible upward continuations and both source correction factors is strictly less than 1.999925 <2. Contradiction.
Therefore every odd-a H2 solution has the compulsory edge 487->61, in addition to 61->31. It also forces 487 to occur as an ordinary prime. This is an actual absolute parent-label result, NOT an exponent bound.

## 3. A second forced parent via edge-consistent tree filtering
For each known edge parent(q)->q, any eligible complete subtree containing q as a proper descendant must contain parent(q). The root of that subtree may itself have a known parent outside and must not be rejected on that account. Filter the table by this necessary condition, now including 487->61 and 397->199 as well as the earlier compulsory edges. This reduces the eligible table at B=1000000 from 7399 to 1072. It is safe for every actual complete descendant subtree and all artificially rooted forests in the upward-cut argument. Apply the singleton cut bound to the compulsory leaf 499:
 D*C_B(3,313,499) < 1.999858.
 Thus the parent of 499 is <=28024. The filtered table has exactly one possible parent, 997, with 997+1=2*499. Hence 997->499 is also compulsory in every odd-a solution.

## 4. Stronger global coloring conclusion (no extension enumeration necessary)
Free compulsory components can now be taken to be
 (103,13,7), (73,37,19), (487,61,31), (127), (397,199), (997,499).
They are pairwise disjoint, unary, and each is entirely one source color. Repeat the two-color 64-assignment cap calculation of PROOF.md at B=100000 with the additional known labels and height costs. It verifies that for X<=13 the ONLY positive candidate is X=3, with the base subtree alone in the five color, yielding e=4<41. Thus X>=14 now follows from the all-size mandatory-edge and coloring caps alone, independently of the earlier 1.7-million-state finite extension search.
The eight merged bands have approximate outward-rounded endpoints
 [1.33333,1.36564], [1.40177,1.43603], [1.46118,1.49731], [1.53619,1.57417],
 [1.65695,1.69792], [1.74201,1.78508], [1.81646,1.86073], [1.91009,1.95625].
Using the exact rational endpoints, the same equidistribution argument bounds the upper natural density of possible positive X by
 (100/69) sum (U-L)/L < 0.285.
Thus more than 71.5% of transfer integers are excluded asymptotically. This is an all-size restriction and leaves infinitely many integers at the level of the bands.

## 5. Scope and reproducibility
Run python3 parent61.py in this directory. All bounds, candidate lists and conflicts use exact integer/Fraction checks. The parent61.log is the output. cap_color.py provides the same finite cutoff plus analytic infinite tail as PROOF.md. No new full UPN is asserted; the remaining odd-a branch can still have unbounded X or growing binary tails. The method establishes mandatory small supply edges independent of both exponent magnitudes, making additional all-size edge filtering possible. No solution of the official H2 or absolute upper a/e/X bound is claimed.
