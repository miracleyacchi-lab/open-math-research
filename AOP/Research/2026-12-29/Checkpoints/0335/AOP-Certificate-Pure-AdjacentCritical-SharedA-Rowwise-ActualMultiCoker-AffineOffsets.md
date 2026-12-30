# Pure adjacent critical ranks with arbitrary small affine offsets via an actual rowwise shared A-arm

This strengthens AOP-Certificate-Pure-AdjacentCritical-OneMissingCell-SharedA-UniversalEvenCore.md. It permits positive lower slack in multiple present owner cells, and proves the shared point's A-arm simultaneously fills the resulting multiple cokers WITHIN each row. Separate local rank opens alone would not imply that joint claim; the proof constructs the precise joint row witness.

## 1. Exact family and arithmetic

Let W be an even physical core as in the one-missing-cell source, with at least two nontrivial factors, M even, w projective dimension sum, C=w−1≥1 and C≤M/2−1. Choose integers
   0≤J≤M−2(C+1), k≥C,
   H=C+J k, q=(J+1)k+C, p=Mk−q.
Then k≤p≤(M−1)k by this J gate. Choose p+1 nonnegative integer slacks ε_j, total ε=Σ_j ε_j, satisfying
   Δ=C+ε≤k.
Put D_j=C+ε_j. Let D=gcd(k,q)=gcd(k,C), k'=k/D, q'=q/D. Require D|ε_j for each j, hence D|D_j. Require
   gcd(p,q') divides ((p+1)C+ε)/D.
These are the exact arithmetic gates. The last is solvable by choosing ε: modulo g_1=gcd(p,q') it asks ε/D ≡−C/D. Since g_1≤M D (p=D(M k'−q'), gcd(k',q')=1), for ANY k≥C+M C² one can choose nonnegative ε/D≤g_1−1 with the required congruence and Δ≤k, taking all ε in one column if desired. This removes any need to choose k divisible by a special multiple in that large-k range. The more precise displayed gates also allow smaller k and distributions.

Let Q_{0,j}≡−(D_j/D)(k')^{-1} mod q'. Choose Q sufficiently large in a solution class of
   p Q ≡ Σ_j Q_{0,j} mod q'.
The gcd gate ensures solvability. Define
   a=kQ, b=(p a+(p+1)C+ε)/q, r_0=pQ.
For all sufficiently large such Q, the physical format W×A_a×B_b has exact true lower floor r_0 and upper ceiling r_0+1, hence all expected ranks. No equality to merely a perfect case: as below the expected real rank lies strictly between them.

## 2. Coordinate grid and local counts

Use Q A blocks of width k and p+1 B blocks. Choose positive missing row counts L_j≡Q−Q_{0,j} mod q' summing to Q, distributed as evenly as possible after choosing the least positive representatives and allocating the remaining q'-multiples. The sum congruence holds by the choice of Q. For large Q all L_j∼Q/(p+1), so Q_j=Q−L_j grow and are positive. Set
   m_j=(k Q_j+D_j)/q.
These integers grow, so we may require m_j≥2 and (m_j−1)C≥k, as well as nonnegative private/shared packet counts below, by taking Q sufficiently large. Summing gives b as stated.

Assign each A row exactly one missing B cell using a disjoint partition of sizes L_j. Put one true point in every other cell; every row has p points, column j Q_j. The literal local count is p m_j+kQ_j+C K_ij, where K_ij=1 if present, 0 if missing. Therefore the local lower slack is ε_j for a present cell, D_j for a missing cell. The total slack per A row is Σ_j ε_j+C=Δ, regardless of which cell is missing.

For all present cells with ε_j=0, the one-owner outside-coordinate theorem AOP-Certificate-OneOwner-OutsideCoordinate-GenuineMixedAllSignsExtension.md gives full rank: here H=C+J k, H_0=C. For the deficient cells with positive slack we prove not only their true independent lower rank but their JOINT augmentation by the same physical additional A-arm restricted to that row.

## 3. A common actual row radial graph with all designated deficient owners

Fix any single A row temporarily. Its p old W×A_k radial labels are shared across all its B cells and are exactly the labels of its p actual points. Use the physical H_0=C graph from AOP-Certificate-General-H-FullHalfSupport-InterpolatingDigitWeights.md, in doubled selected support of C+1 half words E_z,e_z, 0≤z≤C. Use the ordinary weighted cyclic A operator D, with one weight γ>1, and the unweighted polynomial link quotient E_z a_s↦x^{z+s}. Remove J outside coordinate words' k radial kills as in the genuine outside mixed extension. This gives the exact p=(M−1)k−(C+Jk) independent actual old radial labels. Their span injects into the complement of the removed outside space; modulo the full removed outside space their quotient is exactly Q_poly=C[x]_{<k+C}.

Every true graph eigenmark (indexed by τ^{C+1}=1 and δ^k=γ) may serve as a designated true owner with FULL projected residual A/W tangent in Q_poly. This is the same graph owner proof separately at its τ,δ: the genuine W tangent-polynomial rank is w=C+1, A variation has rank k−1, and P_τ (degree C, roots modulus1) is coprime to the A eigenpolynomial A_δ (roots modulus |δ|^{-1}≠1). Their union has rank k+C=dim Q_poly. All these statements hold for this common graph, without choosing different row labels for different owners.

There are (C+1)k such graph eigenmarks. Assign each present positive-slack cell's own radial label to a DISTINCT graph eigenmark. There are at most ε such cells (since every positive slack is an integer≥1), and ε≤k−C<(C+1)k. Thus the assignment is possible. Assign the remaining row point labels to all remaining old radial labels arbitrarily. Present zero-slack cells are not required to have full owner rank at this particular row witness; they will be supplied by their nonempty rank opens later. Missing cells have no own point. The designated positive-slack owners are true physical points, with their respective B_i labels in their own B blocks still free.

## 4. Exact outside and active packet in EVERY deficient cell

A deficient cell means the missing cell or a present cell with ε_j>0. For each deficient cell, allocate J m_j actual external A fibers to the removed outside W coordinates times each B_j basis direction, exactly as in the outside mixed extension. Those directions span the removed outside space independently with old radial directions, and after quotient all graph tails vanish. In a present deficient cell choose its owner's actual B label b0 and complementary B'_j dimension d=m_j−1. Its actual residual owner tangent fills Q_poly⊗b0 by §3. In the missing cell there is no owner and use all B_j, d=m_j.

After outside allocation the external A fiber count α' satisfies respectively
   α' k=(k+C)(m_j−1)−ε_j       (present deficient),
   α' k=(k+C)m_j−D_j           (missing).
These follow directly by subtracting J m_j k from the exact original external column count and using H=C+Jk. Thus write ℓ_j=ε_j or D_j for that cell's positive slack. There are d actual private A fibers available (for m_j large as imposed), with genuine endpoint labels E_C−z_i E_0 at B' basis b_i (or B basis in missing cell), where z_i are the d distinct d-th roots of unity. The endpoints differ in one physical digit, so these are pure. Quotient their independent d k directions to obtain ⊕_i C[x]/(x^C−z_i), with d C-dimensional circular Fourier position space. The remaining s=α'−d≥0 A fibers have
   s k=d C−ℓ_j.
Genuine shared start p_0 uses W coordinate E_{p_0 mod C} and B vector Σ_i z_i^{floor(p_0/C)} b_i. Its A basis column a maps to exact Fourier position p_0+a mod(d C), as in the accepted earlier packet proof. This is a literal physical shared label, not an arbitrary quotient vector.

Choose DISJOINT integer intervals I_j contained in [0,k−1] of lengths ℓ_j for all deficient cells of this row (their total is Δ≤k). In the circular Fourier space of each such cell, use the old s shared consecutive starts beginning immediately AFTER I_j, i.e. at (start(I_j)+ℓ_j) mod(d C), then increasing by k modulo d C. Their s k=d C−ℓ_j consecutive columns fill exactly the complement of I_j in the circle; the private columns were independent. We imposed d C≥k, so all chosen I_j have their ordinary distinct representatives and no ambiguous wrapping. In a present cell the owner slot was already full and disjoint, so this proves its exact independent lower count with coker precisely those ℓ_j Fourier row positions. In the missing cell the same packet proves its independent lower count and its D_j-dimensional coker. This also proves the true original lower ranks after restoring old radial and outside columns.

Use ONE common new physical W label E_0 throughout this row, and for each deficient B_j component of the new point use Σ_i b_i (in its B'_j for a present cell). This is the Fourier start 0 with W coordinate E_0. Its A polynomial column x^a lands at position a mod(d C), hence for 0≤a<k hits a given cell's coker if and only if a∈I_j. As d C≥k, no other column in that range hits the same missing position. Therefore the combined new A-fiber map from the common A block onto the direct sum of ALL deficient-cell cokers has exact full rank Σ ℓ_j=Δ: on the A columns assigned to the disjoint intervals it is a block coordinate basis. No coupling assumption, generic independence of separate projections, or arbitrary owner coker coordinates is used. The underlying new W label is the SAME true E_0, all old row radial labels were shared and chosen ONCE, and every owner slot was actual.

The deficient cells' external A labels in this row are independently selectable from their respective other-column points: different B columns use disjoint sets of such point parameters, none a point of this row. The designated row owners have independent B labels in their own cells. Thus the constructed joint rank configuration is a genuine specialization of the global physical parameter space for this row. Other perfect cells' labels can be left arbitrary at this specialization.

## 5. Simultaneous global actual lower and upper ranks

For each row the above is a nonempty rank-open asserting both its deficient cells' exact lower ranks and their joint augmentation by its new A-block velocities. To express the openness without a moving quotient: require lower rank of each old cell at its expected count, and require full rank of the combined direct-sum old deficient-cell matrices plus the columns of the ONE shared new A-block fiber on their direct sum. These are ordinary nonzero minors in the same physical parameters; the row witness proves all simultaneously. Pulling back to the full global product remains nonempty by the actual parameter independence just checked. For each perfect cell its separate true mixed full rank is a nonempty open as in the one-missing-cell source. All global point labels, including one common new W label and all new B block components, form an irreducible parameter product. Hence all row joint opens and perfect cell opens intersect. They hold on the SAME actual old points and new pure point, even though the witnesses used to prove individual nonempty opens may differ.

At coordinate specialization the global old tangent span is a direct sum of cell spans as already proved in the one-missing-cell source. Thus old rank is M a b−Δ Q. It equals expected column count, since
   r_0(a+b+C)−Mab
     =Q[p(a+C)−q b]
     =−Δ Q.
The old r_0 points therefore have true independent affine tangent spans. Quotienting by their sum leaves exactly the direct sum of all deficient-cell cokers. The new full A velocity splits independently among the Q A blocks. For each row its A-arm only affects its cells, and by the true JOINT row rank it surjects onto the direct sum of that row's deficient cokers (all perfect cell components vanish). Thus the same one new genuine point fills the entire global coker, proving full rank at r_0+1.

Finally 0<Δ Q≤kQ=a<a+b+C, so the expected real rank lies strictly between r_0 and r_0+1. Deleting/appending points proves all ranks expected.

This is an actual adjacent-critical nonperfect theorem for the displayed arbitrary even cores, H=C+Jk and affine offsets, with exact arithmetic gates (automatically some offset for all k≥C+M C²). It does not claim arbitrary a,b, arbitrary H beyond this congruence, or odd cores. No Lean or publication-priority claim.
