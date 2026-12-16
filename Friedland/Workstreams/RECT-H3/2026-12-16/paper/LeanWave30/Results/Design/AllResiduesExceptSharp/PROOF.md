# Wave 29: unpadded three-plane heads

**M (ModTwoPatch29).** Four products cover twelve of the fourteen cross coordinates on a five-node patch. No finite matrix search is invoked; one can use arbitrary distinct owner moments.

**M (ModTwoCross29).** Two genuine exterior products on a 3 by 2 rectangle suffice. Sum the two cells per row and propagate three moment directions through the two neighboring links. The two distinct column directions then separate each pair of cells.

**M (ModTwoBase29).** Construct old heads of every order 3s by either Bose or the directed six-point geometry, with their exact exterior cost. The remaining nodes are indexed by a five-node patch and disjoint triples.

**M (ModTwoHead29).** Start with all 3(n+1) old owners, handle n disjoint triples versus the two new owners in both orientations, and use the four actual patch products. Every head cell is filled except (4,1),(4,2) in the five-node chart.

**M (ModTwoGroups29).** Color the list consisting of two unpaid head slots and all rows and columns by (4,1), (4,2), (0,1), repeatedly. Each group of three (or fewer) is separated by moments 1,4. The color map is injective in each group, including partial groups.

**M (ModTwoLimb29).** For any physical limb remove precisely its two designated head nodes. Split the complement into triples; two neighboring products per triple and one for the removed pair fill every ordinary cell and supply both directions of the one unpaid component.

**M (ModTwoJoint29).** A single genuine product per group, with head support {0,4} × {1,2} and exterior support on the rows and columns of this group, supplies the required group sum modulo proved cells. The first group removes the two head deficits before later groups re-use the same head coordinates. The entire outside rectangle is explicitly subtracted.

**M (ModTwoAssemble29).** Simultaneous assembly of all actual products for the shared local submodule, with both orientations of strips and no parity restrictions. Coefficients are fixed before the target vector is chosen.

**M (ModTwoLocal29).** For q=3(n+1)+2, d=a−q, f=b−q, total final rounding is just ceil((d+f+2)/3) labels, not separate head/row/column roundings. Every specified injection of q owners admits an actual local specialization when q≤a,b and 3ab≤3r+qL. No 15×15 inverse, arithmetical oracle, parity or further restriction is needed.

**M (ModTwoGate29).** All 4≤q≤a≤b, c≠1, 3ab≤3r+qL and cq≤3r yield true GridSpan provided that at least one of q≢2 (mod 3), c≢1 (mod 3), 3r≠cq+1 or 2ab≤2r+floor(2q/3)L holds. This uses the heterogeneous common specialization on actual disjoint owners. The single choice per orientation is equivalent to this arithmetic existence criterion; it preserves the prior selector. Four-plane correction outside this criterion and arbitrary formats not passing any orientation remain separate.

**M (ModTwoResidual29).** Equivalent official H3 residual after adding the above gates in all three orientations. This does not assert unconditional completion of any of the four remaining universal obligations.

**C.** All statements are checked Lean proofs, not extrapolated enumerations. No finite arithmetic sample is a premise.

**O.** The three residuals and prior short obligation in the current exact residual equivalence still require full proofs. This does not claim independent replay of every transitive import or official acceptance.
