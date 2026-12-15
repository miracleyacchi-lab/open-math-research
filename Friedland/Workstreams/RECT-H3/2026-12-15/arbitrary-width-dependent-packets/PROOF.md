# An arbitrary-width extremal block via polynomial coordinate windows

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Partial paper proof, no finite anchors, Lean verification or official submission. Research base 963f760c933b100ebaf400fa05ec6a0b26e84ac1. We use the [projected-Segre span differential](../exact-rational-conormal-interpolation/PROOF.md), §1, for the full rectangle.

## Theorem

For every h≥2, A≥2, let
```
R=A+h−2,   K=Ah−R=(A−1)(h−1)+1,   B≥K,   T≥0.
```
The sum of K generic full tangents in dimensions A,B,h with T generic further third arms has exact corank
```
max(0, hAB−K(A+B+h−2)−hT).
```
When h>2, A>2 this allows K>A, and h is unrestricted. For the attachment's block and Gale formulations it supplies a capacity-optimal block with actual, not separately resampled, factors. It does not show that *arbitrary* prescribed right-hand kernels can be repaired by every such block.

## Proof

Choose the K middle factors as distinct coordinate columns. A conormal consists of B matrices of size A by h, each belonging to the common annihilator W of the K rank-one products of the first and third factors. On each marked middle column, its own first and third conditions also impose a zero row and column in suitable bases. The remaining (A−1)(h−1)=K−1 coordinates are killed by the other K−1 generic products, independently for each marked column on compatible rank opens. The unmarked S=B−K columns are freely variable in W, of dimension R per column. This gives RS=hAB−K(A+B+h−2) remaining scalar dimensions.

The map from K rank-one products in dimensions A,h to their span is dominant on the Grassmannian of K-planes: at each nonzero product the affine tangent has dimension A+h−1=R+1, hence it and the K−1 other general products span the whole ambient space. This holds at all K points jointly by the common nonempty opens, and the differential of the span map onto Hom(span,quotient) is surjective, as in the cited lemma. Thus W is generic of dimension R. It suffices to exhibit one R-plane W, not necessarily itself a genuine kernel at the indicated special position, with a nonzero minor for the extra-arm problem; its rank-open preimage intersects the marked-column opens by dominance.

Choose R distinct complex nodes. Realize W* as the quotient of the A by h tensor product given by polynomial multiplication followed by evaluation at these nodes. The first factor maps linearly onto the polynomials of degree ≤A−2 and the third bijectively onto degree ≤h−1. Products span all polynomials of degree ≤R−1, so this is an actual quotient of dimension R and its dual specifies W. For any chosen h nodes, take a first factor representing the polynomial with simple roots at the other R−h=A−2 nodes. Allowing the third factor to vary now gives exactly the coordinate h-plane on the selected nodes by interpolation.

Assign the T extra arms consecutive runs of h nodes each, from the cyclic repetition of all R nodes. No run repeats a node. Give the arms middle coefficients in the S unmarked columns from T generic vectors in dimension S, every subset of size at most S independent. At a node visited N times we obtain precisely min(N,S) dimensions of the corresponding middle coordinates, independently of the other nodes since the run spaces are full coordinate subspaces. Visit counts differ by at most one, giving total min(hT,RS). If S=0 there is nothing to kill. This proves the exact corank for all T.

## Uneven perfect family with unbounded denominator

For any h≡1 mod 6, h≥7, let
```
K=h²−2h+2,   a=h,   b=h(2h−1),   c=K(h+1),   r=K(2h−1).
```
The strict inequalities follow from c−b=h³−3h²+h+2>0 and (a−1)(b−1)−c=h³−2h²−1>0. The point count is perfect by a+b+c−2=h²(h+1). Permute to dimensions (A,B,output)=(a,c,b) and split b into 2h−1 blocks of width h, with K full points each. In each block all the other r−K labels contribute actual output arms, and h(r−K)=(2h−2)(c−K). Hence the theorem is exactly tight there.

All block rank conditions coexist: for one block the first two factors of the other labels are free, and all these opens intersect in the same irreducible parameter space of block-supported factors. The output variations can be chosen independently in the blocks while the first and second variations stay in their assigned block. This gives the full differential. The usual nonzero abc-row minor of degree ≤2abc admits an integer evaluation in {0,…,2abc} by successive univariate interpolation, and the permutation can be undone. Thus the official fixed-factor conclusion and, equivalently, injectivity in the original Gale coordinates hold. In the permuted Gale gluing the K−h rows per block give zero unused capacity and sum to r−b.

This is not a reapplication of a divisibility or independent-mark split. Indeed gcd(h,K)=gcd(h,2h−1)=1, and gcd(2h−1,h+1)=gcd(3,h+1)=1. The reduced numerators of r/a, r/b and r/c are respectively r, K and 2h−1, each larger than the smaller of the other two axes. Exact budgets force each disjoint block to have precisely the global ratio, so splitting with independent marks fails on all three axes. There is no assertion that this family escapes all other prior constructions. The theorem does not cover every H3 format.
