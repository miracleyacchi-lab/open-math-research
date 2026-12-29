# Eventual critical nondefectivity for binary-many-factor formats with two large axes and arbitrary positive large gap

Mathematical research theorem, not Lean verification. Let k>=2 and delta>=k (integer), and consider W=(C²)^(tensor k), format (2 repeated k times, a, a+delta). For every fixed k,delta in this range, both critical ranks, hence all ranks, have expected dimension for every sufficiently large a. An explicit threshold is below. The previously proved k=2 gaps 2 and 3 are admitted as exact known lane results, with gap3 threshold a>=8, and the already audited k=3 gap3 and gap4 families supply a few small base cases. For all remaining cases the following proof uses only the new one-relation transfer, genuine mixed child states and the attached tiny actual finite certificates. In particular the upper proof has NO missing congruence classes. Novelty priority not asserted; full AOP not asserted.

## 1. Exact arithmetic and general lower-via-mixed-splitting principle

Put q=2^(k-1), g=delta-k+1>=1, h=qg/2, C=delta+k-1. Then D=2a+C, N=2q a(a+delta), and
N/D=q a+h-h C/(2a+C).
If 2a>(h-1) C, the critical lower is q a+h-1 and the critical upper is q a+h. (At exact equality, q a+h-1 fills; no need to use the stable formula for ceil.) Apart from k=2,delta=2 (h=1, already known), h>=2.

Recall the exact mixed corner transfer and one-axis transfer proved in AOP-Certificate-BinaryManyFactors-OneSurplus-Mixed-Uniform.md and FIVE_FACTOR_GAP4_UNIFORM.md. Let a mixed state consist of r actual full tangent spaces, alpha actual A-directed fibers, beta actual B-directed fibers. For r+beta=qn+1 the following hold:

- At dimensions (n,b=n+delta), independence and positive codim plus r+alpha<=q(b-k+1) permit extension (n,b)->(n+1,b+1) with q extra full tangents, same alpha,beta, preserving independence.
- At fixed n and r, increase B by one dimension and add q A-fibers. Independence and positive codim imply independence with codim decreased by one. From codim zero, the full-spanning state remains full under all successive such axial extensions.

These require the pure-mark line-component-spanning theorem, which extends to k=2 as well: the Hadamard graph proof uses q/2=1 complementary coordinate-pair block per A index j. For each j its fractional-linear pole t_j(u) is nonconstant and has nonzero derivative away from the pole. Choose two distinct admissible u values with t_j(u_1)!=t_j(u_2) (fractional-linear injectivity). At each residue both Hadamard coordinates are nonzero; hence vanishing on even H word for two distinct first-factor vectors (1,t_j(u_1)),(1,t_j(u_2)) gives its entire C² span, and vanishing on the odd word uses (1,u_1),(1,u_2). The same component-spanning conclusion follows. This addresses the only use of q/2>=2 in the earlier k>=3 proof; the actual corner and axial kernel maps then have exactly the same proofs. At k=2 each odd corner has k=2 neighbors, one difference.

For the lower critical rank use alpha=h-2, beta=0, r=qn+1 at base gap delta. The mixed codim is h n-C. Suppose there is an actual independent base for some n0 with h n0-C>0. The A-edge capacity is immediate since r+alpha=qn+h-1<=qn+2h=q(n+delta-k+1). Thus mixed corner transfer gives this state for every n>=n0.

Now split the parent A axis into m=h-1 coordinate blocks with n_i differing by at most one and sum a, assign r_i=qn_i+1 full points in each; total q a+h-1. The remaining full points produce exactly alpha_i=q(a-n_i)+(h-2) A-fibers in block i. This follows directly from derivatives toward other A blocks; all columns decompose by the A coordinate slices. Starting from the mixed base at n_i, axial extension t=a-n_i times gives B dimension a+delta and precisely alpha_i, at final codim
h n_i-C-(a-n_i)=(h+1)n_i-a-C.
Write a=m d+s, 0<=s<m. At n_i>=d the bound is >=2d-s-C. Thus all children are independent provided
d>=max(n0, ceil((h-2+C)/2)).
Their independent loci are nonempty opens in the full actual parent point tuple since each child's outside W,B labels can be chosen freely, and simultaneous satisfaction follows by irreducibility. The child's full and A-fiber columns are exactly the actual parent tangent columns, distributed without duplication among the direct blocks. Therefore the pure lower is independent.

Define the explicit lower threshold
L(k,delta)=max( (h-1) max(n0, ceil((h-2+C)/2)), floor((h-1)C/2)+1 ).
All a>=L have the true critical lower independent. The small k=2 gaps 2,3 can instead use the prior all-rank results (for the child use below one can set L(2,3)=8).

## 2. Seed supply for every required k,delta

### 2a. Arbitrarily many binary factors with n0=1

At n=1, a format with k binaries and one B axis of dimension b=k+g (drop the dimension-one A) has r=q+1 full tangent rank independent in these scopes:
- k=3 and b>=5: the actual pure seed (binary3,5) rank5=ambient40 from the gap-four package, followed by B-axis enlargement.
- k=4 and b>=6: attached exact seed rank9*(4+6)=90, determinant57 mod101, followed by B-axis enlargement.
- k=5 and b>=6: attached exact seed rank17*(5+6)=187, determinant66 mod101, followed by B-axis enlargement.
- every k>=6 and b=k+g,g>=1: start with k=5,b=5+g above, and use mixed corner transfer without partials at n=1,b=k_old+g, delta=b-1. Its codim is q_old*g-(2k_old+g)>0 since k_old>=5 and g>=1. Its A-edge capacity r=q_old+1<=q_old(g+1). The transfer n=1->2 increases r by q_old and b by one; the dimension-two new A factor is simply one more binary factor. Thus induction gives the claimed pure rank q+1, with b growing by one per extra binary factor.

Here the simple B-axis enlargement used in the first three bullets keeps the r full points embedded in old B, and their new B-derivative columns are the r W marks in the new slice. These W marks are independent generically since r<=dim W, a nonempty open condition (pure coordinate marks exhibit it) intersecting the old full-tangent independence open. No partial fibers or other assumptions are used.

For n=1, each A-fiber is a pure radial line in W tensor B. Having chosen the independent r pure tangents, one may add alpha=h-2 such pure radial lines independently whenever the expected mixed codim is positive, because pure products span the space. That mixed codim is h-C. Thus n0=1 supplies every case:
- k=3, g>=5;
- k=4, g>=3;
- k=5, g>=2;
- k>=6, g>=1.
These are exactly the ranges with h-C>0 and the pure rank seed scopes above. For example at k>=6, h-C=(2^(k-2)-1)g-2k+2>0.

### 2b. Only finitely many remaining seeds for k>=3

For k=3,g=1 (delta=3), n0=3, alpha=0: existing gap3 lower seed (rank143 in 144). For k=3,g=2 (delta=4), n0=2, alpha=2: existing gap4 mixed lower seed (rank94 in 96). The other five seeds are the attached actual finite-field minors:
- k=3,n0=2,delta=5,alpha=4: rank107, det35.
- k=3,n0=2,delta=6,alpha=6: rank120, det3.
- k=4,n0=2,delta=4,alpha=2: rank191, det74.
- k=4,n0=2,delta=5,alpha=6: rank216, det95.
- k=5,n0=2,delta=5,alpha=6: rank441, det32.
All modulo101; all have exact full mixed column rank and positive codim h n0-C. Together with 2a these cover every k>=3 and every delta>=k.

### 2c. Uniform k=2 seed for all delta>=4, including the upper-mixed base

For k=2, q=2, h=delta-1, C=delta+1. Work at n=2, r=5, b=delta+2. Then W tensor A=(C²)^(tensor 3)=Y, dim8. Put five actual points in five distinct B coordinate slices, with their Y labels P_1,...,P_5 from the attached fixed tiny seed. Each active slice has its own Y tangent (radial plus three derivatives) and the four other Y radial marks. The exact five 8x8 determinant certificates verify these 8 columns independent (det37,22,42,46,57 mod101). The five radial marks M are therefore independent. Each of the b-5=delta-3 empty slices initially has just these five radial columns.

For each empty slice, put one actual A-fiber with a W label w_1 (or w_2), producing two A-direction columns independent modulo M: the rank-seven fact follows from the attached two-empty-square certificate below. Therefore alpha=delta-3=h-2 gives the lower mixed base n0=2 for every delta>=4, with codim delta-3>0. The active and empty columns are independent in separate B slices, and constitute exactly the full parent tangent columns plus the indicated fibers.

For upper base alpha=delta-2=h-1 and delta>=6, use the same placement, with w_1 and w_2 in the first two empty slices. Put one additional A-fiber with pure W label w_* and B label the sum of those two coordinate vectors. The two empty slice blocks each have seven independent columns; the extra two A-direction columns appear in both blocks as the same w_* tensor A. The actual 16x16 block matrix of these 16 columns has determinant90 mod101 (tiny certificate). Hence both slices fill independently, and other empty slices retain their seven independent columns. The entire mixed base is independent with codim (h-1)*2-C=delta-5>0. This one fixed tiny certificate covers all delta>=6, regardless of B width.

For delta=4 or 5, use upper-mixed n0'=3 from the attached fixed seeds, respectively alpha2 rank83 det36 and alpha3 rank93 det32, positive codim. Then the mixed corner transfer gives upper-mixed independence at every n>=n0', exactly as the lower-mixed base, since r+alpha=qn+h<=qn+2h.

No upper-mixed seed is needed for k>=3, because section 3 uses one binary split and only the child's lower theorem.

## 3. Exact upper for k>=3, including every congruence class

Let a be large enough for the stable critical ranks and for the lower theorem of its child (k-1, same delta). The critical upper s=q a+h is even for k>=3. Split one binary factor into its two coordinate lines and put t=s/2 actual child points in each line. The child has q'=q/2, g'=g+1, h'=q'g'/2=h/2+q/4. Its critical lower equals q'a+h'-1 in the stable range. Our t=q'a+h/2 is <= that value because q/4>=1. Thus t child tangents are independent (delete whole tangent blocks from the proven lower critical configuration as necessary). The child's tangent dimension is D-1 and ambient dimension N/2.

Each binary slice receives t full child tangents from its own points and t radial child lines from the opposite set. After an independent t-tangent span has been chosen, generic actual pure radial points fill the remaining quotient since pure points span and
t(D-1)+t=tD=(N+hC)/2>N/2.
This filling condition is a nonempty open in the two actual point groups. The analogous filling in the other slice is also a nonempty open, so both occur simultaneously in the irreducible product. The original full tangent span fills exactly at s. No residue assumption on a is used.

For k>=3, delta>=k, the child's lower scope is always available from section 2/1: if k-1=2 and delta=3 use the previously proved gap-three lower; otherwise its gap is >= its k and its h>=2. Thus an explicit final threshold for k>=3 is max(L(k,delta), L(k-1,delta)). (One may use threshold 8 for the child k=2,delta=3.)

## 4. Exact upper for k=2, all sufficiently large widths

For k=2, delta>=4, use the upper-mixed n0' seed from section 2c with alpha=h-1, beta=0,r=qn+1. Its base codim is (h-1)n-C. Split the parent A into h coordinate blocks n_i differing by at most one, all >=n0', and put qn_i+1 full points in each, total qa+h. Each block receives q(a-n_i)+h-1 A-fibers from outside. By increasing B axially a-n_i times, its final expected codim becomes
(h-1)n_i-C-(a-n_i)=h n_i-a-C<=0
because h ceil(a/h)-a<=h-1=delta-2<C=delta+1. The axial result fills every such block (through exact zero codim then preserving full spanning). The child full conditions are simultaneous nonempty actual opens as before, hence the whole parent fills. No rounding congruence is missing. The final explicit threshold is max(L(2,delta), h*n0'), where n0'=2 for delta>=6 and 3 for delta4/5. In particular delta4 threshold9, delta5 threshold12, delta>=6 threshold at most (delta-1)(delta-2). Smaller widths are not claimed by this new theorem; prior delta2/3/4 proofs can of course independently cover their audited ranges.

## 5. Result, scope and proof evidence

For every specified (k,delta), the final threshold gives both critical ranks; deletion/addition then gives the expected dimension at every rank. The theorem is uniform in k and delta, not just isolated finite experiments. It covers fixed arbitrarily many binary factors, arbitrary large positive gaps, and all sufficiently large a (not only subsequences). Finite complement in a for each k,delta does not mean finite complement across infinitely many k,delta, and the theorem does not address balanced small gaps delta<k or general nonbinary factors.

The attached actual physical integer inputs include the tiny binary3 Y/empty-block seed, two pure large-factor bases and seven mixed bases. The exact verifier independently constructs every actual product-coordinate tangent and A-fiber matrix and separately checks chosen original minors by transposed elimination modulo101. All nonzero mod101 determinants give nonzero integer determinants in characteristic zero. All theorem statements use these finite witnesses only where specified; no numerical genericity or abstract surrogate point spans. Shared gap3/gap4 seed hashes and proof paths are recorded in the previously published packages. No H3/Lean computation.
