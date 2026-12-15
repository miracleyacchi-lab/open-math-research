# Odd-index transfer-color bands, forced 397, and exclusion of X<=13
2026-12-15 JST. Elementary paper-level all-size necessary conditions plus exact finite arithmetic exclusion. No unconditional upper bound on X or a, no Lean proof or official H2 closure.

## 1. Setting
For the assigned H2, let a=v2(n) be odd, e=v5(n)>=41, 8 not dividing e, and n=2^a 5^e prod_{p in P}p, all ordinary primes P distinct outside 2,5. The defining identity is
 (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p.
An ordinary prime has exactly one supplier counted with multiplicity. Its row p+1=2^h 5^w prod(children) has h>=1,w>=0. Ordinary children decrease in label, so the two source forests are disjoint, and every complete descendant subtree belongs to one of them.
Let X be binary-side five-charge (direct five valuation zero because a is odd); Y is the five-side dyadic mass. Exact cancellation gives
 R=5^X/2^Y=(1+2^-a)F2,
 2/R=(1+5^-e)F5,
 Y=floor(log2(5^X)),
where F_i are products (1+1/p) over their respective forests. In particular X>=1.
H2 has a>=14: a=1 would give only the ordinary binary root 3 and no binary charge; 3,5,7 excluded by H2, 9 repeats 3 in the binary numerator, 11 forces the ordinary root 683 supplying a second 3, and 13 forces the path 2731->683->3 in addition to direct 3. The primes 683,2731 can be checked by trial division (2^11+1=3*683, 2^13+1=3*2731).
The binary numerator directly supplies 3, so e cannot be odd; all other ordinary primes are 1 mod3 (otherwise another 3 would be supplied). Every such row has h+w odd.

## 2. All-size path upper bound, applied in each color
The method is inherited from Graham's ascending-path comparison and our absolute-abundance-exclusion report. We give the exact argument here.
For cutoff B=100000 make the table of complete eligible trees with root p<=B: factor p+1, discard 2,5, reject repeated ordinary factors, invalid child trees, or intersecting child trees. Every child label is smaller, so increasing prime order computes the table exactly. Fixed actual root trees are disjoint from other trees and cannot have an additional ordinary ancestor. Remove their labels and all excluded labels (which must be truly absent from the color being bounded) and discard any tree meeting the removed labels. For each remaining p define best(p)=(1+1/p)*max(1,best(r) over eligible r<=B supplying p). This is computed in decreasing p order.
Select one child per nonleaf in an actual forest; selected edges give disjoint ascending paths starting at its distinct leaves. The abundance of the path portion <=B is bounded by best(leaf). Above B, along each path p_{i+1}>=2p_i-1; multiplying the comparison factors telescopes to (p_0+1)/(p_0-1). Thus any further tail on a path already started below B contributes at most (B+2)/B. A leaf above B has label 2^h5^w-1, and summing 2/(p-1) over all such pairs gives upper bound
 S=2/(B-1)*(2*(floor(log_5(B+1))+1)+5/4).
Indeed for each w<=floor(log_5(B+1)), sum the geometric h-tail above B+1, at most 2/(B+1); for larger w sum the full h,w-tail, at most (5/4)/(B+1). Convert 2/(2^h5^w-2) to at most 2(B+1)/(B-1) times 2^-h5^-w. Product of path factors <=1/(1-S). Thus the exact rational cap is
 C=F_fixed * prod_{eligible unremoved small leaves} best(leaf)*(1+2/B)^{#small leaves}/(1-S).
This overcounts sharing between paths and allows every eligible leaf, so it is safe even with arbitrarily many primes above B. This argument works either for the whole forest or for each color independently.
Let H2fac=1+2^-14, H5fac=1+5^-41. When e=2 mod4, 13 is a true five root (5^2+1=26 divides 5^e+1), owning 7. With fixed roots 3,13, cap_color.py verifies H2fac*H5fac*C<2, contradiction. Thus e=4 mod8. Consequently 313 is a true five root (5^4+1=626) with its complete subtree 313->157->79.

With 3,313 fixed, the same checker excludes absence of each of
 7,13,19,31,37,61,73,103,127,199,499,397.
In particular the new mandatory prime 397 comes from an exact cap for the forest missing 397:
 H2fac*H5fac*C < 1.999667 < 2.
Its row 397+1=2*199 forces the previously mandatory 199 below it. These are all-size implications, not finite searches over a or e.
For the remainder we deliberately use the weaker compulsory components before including 397, to keep the certified replay stable:
 binary fixed (3), five fixed (313,157,79),
 free (103,13,7), (73,37,19), (61,31), (127), (199), (499).
Each of the six free components must be entirely one color. Its product is respectively 128/103,80/73,64/61,128/127,200/199,500/499. The fixed products are 4/3 and 320/313.

## 3. Unconditional all-size transfer bands
Enumerate the 2^6 color assignments of the six free compulsory subtrees. For a given assignment let L2,L5 be the products over compulsory labels in that color. Compute C2 with fixed root 3 and every compulsory five label excluded; compute C5 with fixed root 313 and every compulsory binary label excluded. They are valid upper caps even if any free component is internally attached to unknown ancestors. Set U2=H2fac*C2 and U5=H5fac*C5. Necessarily
 max(L2,2/U5) <= R <= min(U2,2/L5).
The dyadic budget also requires sum of h over compulsory five labels <=Y. cap_color.py computes these bounds entirely using Fraction; the union (ignoring the height filter) merges into eight intervals. Outward rounded illustrative endpoints:
 [1.33333,1.36564], [1.39890,1.43603], [1.46118,1.49816], [1.53473,1.57417],
 [1.65695,1.69965], [1.74113,1.78508], [1.81646,1.86456], [1.91009,1.95625].
The exact endpoints, not the rounded display, are used in comparisons.
In particular R=2^{fractional_part(X log2 5)}. Since log2 5 is irrational by unique factorization, irrational rotation is equidistributed (e.g. the geometric sum for every nonzero integer Fourier frequency divided by the number of terms tends to zero, and the Weyl criterion). The upper natural density of positive integers X satisfying the union is at most sum log2(U/L) over the disjoint merged intervals. Since ln(U/L)<=U/L-1 and ln2>69/100 (already 2*(1/3+1/81)>69/100), the checker verifies
 (100/69)*sum (U-L)/L < 3/10.
Numerical summary 0.294773895. Thus more than 70% of positive integer transfer values are excluded asymptotically, without assuming an upper bound on X. This is a necessary-condition density bound, NOT evidence that the remaining candidates correspond to solutions.

## 4. Exact exclusion of X=1,...,13
For each X in this finite interval use only compulsory lower products L2<R and L5<2/R and total compulsory five dyadic height <=Y. Strict inequalities follow from the source factors >1. check.py obtains:
 X=1,2,4,5,6,7,8,10,11,13: no assignment.
 X=3: only five base 313 subtree, Y=6 entirely used, so e=X+1=4, contradiction.
 X=9: sole assignment adds component (61,31) to the five base, known height 12, unknown h-budget 8. Known W=1.
 X=12: sole assignment adds (61,31),(127),(199),(499), known height 24, unknown h-budget 3. Known W=6.
In both assignments the extra compulsory component roots cannot be true five roots: their labels are not 1 mod8. All nonbase true roots p of five source must have v2(ord_p(5))=3 since e=4 mod8 and 5^e=-1 mod p. Thus p=1 mod8 and h=1, and if u is the odd part of p-1 then 5^(4u)=-1 mod p. These are necessary root tests.

For completeness of the extension search, keep base 313 as fixed true root, and contract the additional compulsory subtrees into marked terminals. They must appear exactly once, cannot appear at root for X=9,12, and use no UNKNOWN height in the search. Starting with 1,...,K root holes (K remaining unknown height), replace holes by marks or unknown rows (h,w,number of child holes). Evaluate every still-unresolved hole as -1 and every inserted mark as its actual root value; evaluate all visible rows. Let F=626*product of the resulting other root values, an even integer. In any actual completion, the minimum own charge m at a frontier hole gives F=5^e+1 mod 5^m by substitution, so m<=v5(F-1); every actual row charge is less than e (X>=1). Therefore one may always reveal a minimum-charge hole with w in 0,...,v5(F-1), or insert the known mark occupying it. The algorithm tries every possible such hole and value (it permits any mark independently, which only enlarges the search). The unknown height increases at each unknown row, marks are used at most once, and total holes cannot exceed remaining height plus remaining marks. This gives finite depth and branching even with no a priori exponent bound on e.
Reject only necessary violations: known h-budget, duplicates or labels in any compulsory component, closed labels <=1, not 1 mod3, small exact prime divisor, or closed-unknown abundance product >=(2/R)/L5; plus wrong h or order test on roots. In particular no probable-prime classification is used to conclude exclusion. Any genuine completion satisfies every pruning condition. At a terminal require all marks, exact unknown height K, e=X+known W+unknown W>=41, e=4 mod8, and exact source identity F=5^e+1.
Completed executions:
 X=9: 1,733,020 states, 1 complete height/mark candidate, its e<=24; zero accepted identities.
 X=12: 36,228 states, 3 complete height/mark candidates, all e<=24; zero accepted identities.
Both were replayed with identical state counts and zero identities, second replay additionally records max closed e=24. Thus
     a odd in the assigned H2 implies X>=14.
This strengthens the earlier X>=7 without proving an upper bound. The new 397 requirement could further shrink the X=12 search but was not needed.

## 5. Limits and proof direction
Neither the density constraint nor the exclusion X<=13 eliminates arbitrarily large X: the eight intervals are nonempty and irrational rotation revisits them infinitely often. They also do not bound a for fixed X. The existing five-frontier bound e<5^X still applies; odd a may in principle escape via multiple growing binary paths even for bounded X. No complete H2 proof, official submission, formal kernel check, or exhaustive novelty claim.

Sources and reproduction:
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Graham (1989), Unitary Perfect Numbers with Squarefree Odd Part, https://www.fq.math.ca/Scanned/27-5/graham.pdf .
- Previous absolute-abundance-exclusion-20261215, local proof abundance_cap/PROOF.md, and five-frontier transfer enumeration deliver/PROOF.md (both read and used).
- Previous small-leaf-packet-budget-20261215: https://github.com/miracleyacchi-lab/open-math-research/tree/77c28e82fb9a8eaa775d983f4576d576bb1e889c/Erdos1052/Reports/small-leaf-packet-budget-20261215 .
- python3 cap_color.py 100
- python3 check.py 1 2 3 4 5 6 7 8 9 10 11 12 13 --search
The log replay.log records X=7,...,13; the small X=1,...,6 are independently instant ownership checks described above.
