# Multiple owners on diagonal overlapping tangent stars: actual cross-arm rank

This is an exact multi-owner extension of the one-owner width-two negative-slack theorem. Unlike the disjoint-star method it allows the physical W stars to overlap. It handles the cross W-arm directions by a genuine relative rank-open argument, not by independently selected projected vectors.

## 1. Physical coordinate geometry

Let W be a physical product of vector spaces of ambient dimension M and w=sum of projective factor dimensions, C=w−1. Suppose K≥2, K|M, and TWO distinct physical factors each have dimension at least K. In those two factors choose the first K coordinate basis vectors; fix standard pure labels in all the remaining factors. Take K owner W coordinate words w_i indexed by the diagonal pair (i,i), 1≤i≤K. Any two differ in exactly two physical factors.

Their actual W cone tangent stars consist of each center and its one-digit neighbors, dimension w+1 each. For two different centers i,j, the stars intersect in exactly the two cross words (i,j) and (j,i) in the selected factors (all other factors fixed); no coordinate word belongs to three stars. Every other star neighbor is unique. Assign each ordered cross word (i,j) to star i (its first selected coordinate), and assign all unique words to their own stars. This gives disjoint coordinate subspaces S_i, each of dimension
   M_*=w+1−(K−1)=w−K+2,
with the center w_i and all its assigned neighbors. Each owner has exactly k=K−1 omitted W-neighbor directions, the words (j,i) in other assigned stars. Each star i likewise has exactly k incoming cross words c_{i,j}=(i,j), j≠i, and these are distinct actual coordinate neighbors, independent modulo its center.

Set C_*=M_*−2=w−K, g=M/K. The actual disjoint S_i imply g≥M_*. Assume C_*≥1 (the exceptional smallest W22,K2 case C_*=0 is not needed here). Since the two physical factor dimensions are at least K, w≥2(K−1), so
   k=K−1≤C_*+1.
Also C=C_*+k. This is exactly the negative slack range in the earlier one-owner width-two theorem.

## 2. Actual local counts, outside allocation and one-owner lower ranks

Let A dimension n=2, B dimension m≥2. Use K genuine own full points (one per chosen center), with inclusive counts R_B=K P0, R_A=K Q0 and external counts K(P0−1),K(Q0−1). Suppose
   2g m=P0 m+2Q0+C,
   1≤P0/2≤g−1, 1≤Q0/m≤g−1,
   h_B=2(g−1)−P0≥C_*,  h_A=m(g−1)−Q0≥C_*.
The whole expected mixed rank is exactly 2M m. Notice this per-owner count, considered as a one-owner active problem with parameter C_* instead of C, obeys
   P0 m+2Q0+C_*=2g m−k.
Thus it is a lower one-owner state of slack k in the precise earlier theorem.

There are M−K M_*=K(g−M_*) standard pure coordinate words outside the assigned stars. Allocate g−M_* distinct outside words to each owner. Use the outside-star allocation from the general negative-slack width-two theorem with effective g,C_*,k. It depends only on explicit coordinate outside words and numerical capacity, not existence of a separate physical g-dimensional core. Namely choose u,v with u+v=g−M_*, u≤floor((h_A−C_*)/m), v≤floor((h_B−C_*)/2). Their floor capacities suffice since the exact algebraic condition is (C_*−k)/m≤C_*−parity(P0+C_*), which holds for C_*≥1,k≥1,m≥2. Fill each of the u allocated words by two actual external B-fibers and each of the v words by m actual external A-fibers. These are genuine pure coordinate W labels at A/B coordinate vectors. Their blocks are independent, outside every owner tangent star (the union of assigned stars equals the union of full owner W stars).

The adjusted per-owner counts P'=P0−2u, Q'=Q0−m v satisfy the exact local lower equality
   P' m+2Q'+C_*=2 M_* m−k,
and the literal density/owner gates, as proved in that negative-slack allocation. Within the assigned star S_i treat it temporarily as a single vector space of dimension M_*. Its one-owner full tangent at center w_i has W directions exactly S_i (the k omitted true W directions are NOT counted in this local tangent). By AOP-Certificate-OneOwner-WidthTwo-NegativeSlack-ActiveSlot-General.md, it has an actual independent lower mixed witness with local rank 2 M_* m−k. In particular the local coker dimension is precisely k. All P'−1 and Q'−1 local external labels are currently arbitrary vectors in this assigned star and true A/B vectors in the single-vector problem.

## 3. Exact completion of each local coker by the other own W arms

We show the local data of all stars can be chosen so the k specific incoming cross arms
   c_{i,j}⊗a_j⊗b_j, j≠i,
are independent in the coker of the lower local state in S_i. Here (a_j,b_j) are the actual own A/B labels belonging to star j; they will NOT be chosen independently for each target.

First fix any independent lower local state in S_i, with coker Q_i dimension k. The images of true simple tensors v⊗a⊗b with v∈S_i span Q_i, since such tensors span the entire ambient. Thus the property that k freely variable simple tensors have independent images is a nonempty polynomial rank-open. The additional property that their W factors v_j be independent modulo the center line C w_i is also a nonempty open on the same product of vector parameters: dim S_i−1=w−K+1≥K−1=k. Intersect the two nonempty opens. There is now an invertible linear map in GL(S_i) fixing the center w_i and mapping these k W factors respectively to the prescribed incoming coordinate words c_{i,j}, since both sets (together with the center) are independent. Apply it to the entire local rank witness and these k simple vectors. The local owner remains centered at w_i, its true single-vector W tangent spans S_i unchanged, and all external local W vectors remain arbitrary allowable vectors. The lower rank is preserved, and the incoming projected simple vectors with the exact prescribed W words have independent coker images. This is one existence witness on the parameters for the ith local data and the other owners' free A/B labels.

Now consider the common product parameter space for all K local state data (owner A/B labels and external active W,A/B labels, owner W centers fixed). Each augmented rank condition for target i is a nonempty rank-open on this full product, since the projection to its own local data plus the other owner A/B labels is surjective and we just supplied the requisite witness. Other owners' own local rank conditions need not be imposed for this individual existence proof. Intersect all K augmented rank-opens, and the nonempty open where all external active W labels have nonzero center coefficient. The parameter space is irreducible, so their simultaneous intersection is nonempty. Thus the chosen own A/B labels are genuinely the SAME for every target's incoming arms, and every local augmented system is full. This step is an actual relative orbit and common-open proof, not an assumption that arbitrary projected directions are generic.

## 4. True pure lifting with overlapping physical stars

We must realize the local external active W vectors simultaneously in the original physical product, in spite of the overlaps of full stars. Scale all assigned noncenter coordinate words in every S_i by an auxiliary nonzero parameter ε, keep the centers unscaled, and leave outside coordinate words unscaled (they will be killed by the full coordinate fibers).

For a chosen active external vector of S_i with nonzero center coefficient β, take the actual pure product chart at the center w_i. Put all its assigned one-digit variations equal to ε times the desired active neighbor coefficients divided by β. Put the omitted one-digit variations (changing first selected factor i to j≠i) exactly ZERO. Scale the full pure vector by β. Its S_i projection in the scaled abstract basis is exactly the chosen active vector. Any shared word assigned to another star but in the original full tangent star of i is one of those omitted one-digit words, hence has coefficient zero identically. Every other coordinate word in another assigned star differs from w_i in at least two digits; its coefficient is O(ε²) (a product of at least two chart perturbations). If that word is a scaled neighbor, its abstract coefficient is O(ε); if it is another unscaled center, it remains O(ε²). Thus all off-assigned-star external components vanish at ε=0 in the scaled coordinates. Components on outside words are removed by the already filled true coordinate blocks.

Each actual own W center is kept fixed. Its W-factor cone tangent contains the original full star, split exactly into its own assigned star directions and the k omitted coordinate W-arm directions. For every scaled neighbor direction multiply the corresponding W-tangent column by ε to express a unit column in the scaled abstract basis (valid invertible column rescaling when ε≠0). The omitted ones become exactly the incoming cross columns c_{j,i}⊗a_i⊗b_i in their target assigned stars. All own A/B direction columns use the unscaled center and remain in their own star. This is the actual physical tangent column family, with the radial line counted once; the local truncated tangents and omitted arms form the full independent set of own tangent basis directions.

After quotienting the filled outside blocks, the full matrix expressed in these explicit scaled bases and columns has entries polynomial in ε. At ε=0 all external labels project only to their assigned stars; the ordinary own tangent directions stay in their assigned stars; the omitted arms are the exact cross columns of §3. Consequently each target star has its full-rank augmented local system, with no cross contamination of ordinary labels. Their combined rank is full 2K M_* m, and restoring outside blocks gives 2M m. A nonzero full-rank minor at this abstract limit is a nonzero polynomial, hence nonzero for some ε≠0. At those values every external W label is a genuine pure vector, every owner is its true physical coordinate point, every tangent column scaling is invertible, and the actual full rank follows. There is no claimed nonphysical ε=0 final witness.

This proves the exact K-owner perfect mixed state under §2, for any actual two selected factors of dimensions≥K and K|M, including cases where distance-three disjoint stars are impossible.

## 5. Actual pure perfect grid corollary

For the same physical W and K, choose integer
   g≤P0≤2g−M_*=2g−C_*−2
and any m≥2 with ((2g−P0)m−C) even. Set
   Q0=((2g−P0)m−C)/2,
   a=2Q0=(2g−P0)m−C,  b=P0 m, r=K P0 Q0.
These are positive integers and a≤b. In fact 2g−P0≥M_*=C_*+2, C=C_*+k≤2C_*+1. For m=2 this gives Q0≥(2(C_*+2)−(2C_*+1))/2=3/2, hence integer≥2; for m≥3 it gives Q0−m≥[C_*(m−1)−k]/2≥0. Thus Q0/m≥1, and the upper density and P0/2 gates follow from P0≥g≥M_* and the displayed upper bound. We also have h_B≥C_* by that upper bound, h_A=((P0−2)m+C)/2≥C_* since P0≥g≥M_* and m≥2.

Now a+b+C=2g m and M=K g, so the pure expected rank is exactly M a b/(a+b+C)=K P0 Q0. Split A into Q0 blocks of width2 and B into P0 blocks of width m, placing K pure owners in each cell. Each exact local mixed input has K own full points, K(P0−1) external B-fibers and K(Q0−1) external A-fibers, all from distinct actual neighboring cells. The theorem just proved supplies a nonempty full-rank open for the cell using genuine labels. The established common parent open argument applies because the relevant own, row, and column point-label groups are disjoint and freely variable in their physical blocks; the pullbacks of the finitely many cell opens intersect on their common irreducible product. Centers may be specialized differently in different cell witnesses for this nonempty-open existence argument; no contradictory simultaneous fixed choices are required. Thus the parent pure perfect rank follows.

These are exact mixed and pure perfect families, not all K, all aspect ratios, or all nonperfect ranks. No Lean validation or priority claim.
