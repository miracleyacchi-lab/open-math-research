# Multiple owners from disjoint physical Hamming tangent stars

This is an actual multi-owner rank theorem using the previously proved one-owner active-star constructions, with exact code and count gates. It is not a blanket assertion about arbitrary K mixed states.

## 1. Disjoint-star physical chart specialization

Let W be a physical product of vector spaces with a fixed coordinate pure basis of ambient dimension M. Set w=sum of projective factor dimensions, C=w−1≥1, and M0=w+1=C+2. Suppose K coordinate pure words w_1,...,w_K can be chosen at pairwise Hamming distance at least 3, i.e. any two differ in at least three physical-factor indices. This is a literal coordinate code condition, not a grouping of factors. The coordinate tangent stars S_i, consisting of w_i and all its one-digit neighbors, each have dimension M0 and are pairwise disjoint coordinate sets by triangle inequality. Let V_i be the span of the M0−1 neighbor words in S_i.

We need to use active one-owner rank witnesses on these stars without incorrectly assuming arbitrary vectors in an individual star are genuine pure vectors in W, or that projected labels for different stars can be varied independently at finite parameters.

Scale every neighbor coordinate basis vector in every S_i by a common nonzero auxiliary ε, leaving the centers w_i unscaled. All outside basis coordinates may remain unscaled. This is an invertible abstract basis change for ε≠0, not asserted to be a product factor change. For an arbitrary active vector in S_i with nonzero center coefficient β, choose the actual physical pure chart at w_i as follows: each physical factor has base coordinate 1, and one-digit perturbations ε times the desired neighbor coefficient divided by β; scale the total pure product by β. Then its S_i coordinates in the stated scaled abstract basis are exactly the desired active vector. A word in any other S_j differs from w_i in at least two digits, so its original-coordinate coefficient is divisible by ε². If that word is a scaled neighbor, its abstract coefficient is divisible by ε; if it is the unscaled center, it differs in at least three digits and its coefficient is divisible by ε³. Hence every off-star component on other S_j tends polynomially to zero at ε=0. Any other outside components are irrelevant once the outside coordinate blocks are filled.

The actual owner point W label is kept exactly w_i, and its W tangent consists of the coordinate neighbor vectors in S_i. In the scaled basis those neighbor tangent columns are ε^{-1} times standard coordinate basis columns; multiply each such column by ε, permissible for ε≠0, giving polynomial abstract columns that are exactly the unit neighbors. No W tangent has components in any other star. Owner A/B derivative columns use the unscaled center and also stay in its own star. Thus the full own tangent at w_i⊗a_i⊗b_i is the same true single-vector active-star tangent in the abstract ε=0 limit.

Consequently, if we have separate one-owner active mixed rank witnesses in each star, using active external W labels with nonzero center coefficient, their independently chosen physical pure charts yield a rank matrix after outside quotient which is polynomial in ε, block diagonal at ε=0, and genuinely physical for all ε≠0. A nonzero full-rank minor at block-diagonal ε=0 is a nonzero polynomial, hence stays nonzero for some ε≠0. This is legitimate specialization in moving abstract bases and scaled tangent columns; ε=0 itself is not claimed as a physical witness. For each active witness the center coefficient condition causes no restriction on existence: its actual single-vector external-label nonzero minor open intersects the dense open where all those center coefficients are nonzero.

## 2. Exact multi-owner assembly with counts

Assume K divides M, put g=M/K, and g≥M0 (also necessary for the code capacity). Let physical A,B have dimensions n,m. Let inclusive directional counts be R_B=K P0 and R_A=K Q0, with K true own points, external counts K(P0−1) B-direction fibers and K(Q0−1) A-direction fibers. Suppose
   g n m=P0 m+Q0 n+C.
Then the whole mixed state is exactly perfect. For each star allocate g−M0 distinct outside coordinate words; all outside words are thereby used because their count is M−K M0=K(g−M0). Within that owner's budget, suppose we have nonnegative integers u,v with u+v=g−M0 such that the adjusted inclusive counts
   P'=P0−u n,   Q'=Q0−v m
are valid for an established single-vector one-owner mixed theorem with active ambient dimension M0. This is exactly the outside-allocation gate, not arbitrary removal: fill each of its u outside words by n true B-direction labels using the A coordinate basis, and each of its v outside words by m true A-direction labels using the B coordinate basis. These are external fibers only. Every outside word gives an independent n m block, disjoint from all owners' W tangent stars. The adjusted equality is automatically M0 n m=P' m+Q' n+C. Use the one-owner active witness per star; the external counts sum precisely K(P0−1),K(Q0−1) when all outside allocations are included. Section 1 yields the actual simultaneous full rank.

There is no requirement that K itself be the reduced gcd-derived grid count, only that these literal counts and exact equality hold. No result follows if one cannot choose K distance-three physical words or cannot meet the active-count gates.

## 3. Explicit arbitrary-core multi-owner width-two theorem

For n=2, define per-owner density and H gates
   1≤P0/2≤g−1, 1≤Q0/m≤g−1,
   h_B=2(g−1)−P0≥C, h_A=m(g−1)−Q0≥C.
Under these and the exact equality, the outside allocation from the earlier width-two source works with effective dimension g (it uses only coordinate outside words, not a fictitious g-dimensional physical core). For m≥2 choose
   u≤floor((h_A−C)/m), v≤floor((h_B−C)/2), u+v=g−M0.
Both capacities are nonnegative; their floor sum is at least the outside count exactly when C/m≤C−ζ, ζ=parity(P0+C). This follows from the same explicit floor algebra as the one-unit width-two source, with ε=0. For C≥2,m≥2 it holds. For C=1 and m≥2 the perfect equality forces P0 m odd, so P0 odd, ζ=0, and it holds too. For m=1 one can instead use the true one-axis terminal per star after outside filling, or apply the same capacities directly when feasible; in this note the stated unconditional width-two assembly is for m≥2. The adjusted counts have the exact H/density gates and the accepted active single-vector one-owner width-two theorem gives full rank.

Thus every such width-two perfect mixed state with a genuine distance-three K-code and stated per-owner gates is nondefective for m≥2. Separately, whenever g=M0 there are no outside words; any independently proved one-owner mixed rank on the single vector space of dimension M0 assembles in all widths directly. For example W=(2,2,2), M=8,C=2,K=2,g=4 admits two opposite binary corners (distance3), so the accepted C2 K1 active single-core theorem gives the all-width K2 mixed theorem under these per-owner gates. No assertion about larger K without a literal code.

## 4. Genuine pure perfect affine corollaries

For any fixed physical W admitting the above distance-three K-code with K|M and g=M/K≥M0, choose an integer
   g≤P0≤2g−C−2
and any integer m≥2 such that ((2g−P0)m−C) is even. Set
   Q0=((2g−P0)m−C)/2,
   a=2Q0=(2g−P0)m−C, b=P0 m, r=K P0 Q0.
Then Q0≥1,a≤b, d=a+b+C=2g m, and the pure expected rank is exactly M a b/d=K P0 Q0. Split A into Q0 blocks of width2, B into P0 blocks of width m, placing exactly K true owners in each cell. The same exact grid argument gives each cell inclusive B/A counts K P0,K Q0; the external marks from different row/column cells are literal genuine labels. The per-owner gates are automatic: P0/2 in [1,g−1], Q0/m≥(C+2)/2−C/(2m)≥1 and ≤g−1, h_B=2g−2−P0≥C, h_A=((P0−2)m+C)/2≥C (P0≥g≥C+2). The actual K-owner width-two theorem therefore gives full local rank, and the common parent parameter opens imply pure full rank r.

These affine slopes use effective g and the actual physical code. They may overlap previously known pure families; no priority claim or nonperfect inference. The result does not fabricate disjoint W stars when no code is available, nor use a nonphysical ε=0 witness as final. No Lean verification.
