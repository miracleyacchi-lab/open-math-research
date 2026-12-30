# Actual pure adjacent critical ranks by one missing cell per A row and one shared point

This is a genuine pure Segre all-rank theorem on infinite nonperfect affine rational families, not merely a local mixed rank statement or perfect rays. It uses the actual outside-coordinate one-owner theorem and the exact projected directional packet theorem. The shared extra point repairs all old deficient cells simultaneously through its independent A-direction velocities.

## 1. Exact parameter family

Let W be a physical product of at least two nontrivial factors with an even physical factor, M=dim W even, w=sum of its projective factor dimensions, C=w−1≥1. Assume C≤M/2−1. Choose any integer
   0≤J_0≤M−2(C+1).
Choose an integer k≥C such that the following arithmetic gates hold:
   H=C+J_0 k, q=k+H=(J_0+1)k+C, p=Mk−q,
   k≤p≤(M−1)k,
   D=gcd(k,q) divides C,
   gcd(p,q/D) divides C/D.
The last condition supplies the congruence below. In particular ALL these gates hold for
   k=C² M L, L≥1 integer.
Indeed then D=C, k'=k/C=C M L and q'=q/C=(J_0+1)k'+1 coprime MC; hence gcd(p,q')=1. The bound on J_0 gives p≥(2C+1)k−C≥k and q≥k, so the natural density holds. For a≤b one may impose p≥q (otherwise simply transpose the two axes).

Write k'=k/D, q'=q/D, C'=C/D, so gcd(k',q')=1. Let Q_0 be the residue −C'(k')^{-1} modulo q'. Choose Q sufficiently large in any solution class of
   p Q ≡ (p+1) Q_0 mod q'.
This congruence is solvable by the displayed gcd gate, since gcd(p,q') divides C' and thus Q_0. Define
   a=k Q, b=(p a+C(p+1))/q, r_0=p Q.
The constructed b is an integer by the choices below. We prove true expected rank at EVERY rank for the physical Segre W×A_a×B_b. In particular exact adjacent critical ranks are r_0 independent and r_0+1 full.

For large M relative to w, these are central aspect families, not only near-unbalanced. For example if M≥4C and M even, the choice J_0=M/2−2 is admissible (when nonnegative); then p/q approaches (M/2+1)/(M/2−1) as k increases among the stated multiples. Each fixed k and J_0 gives infinitely many admissible Q and one affine rational aspect family.

## 2. Exact one-missing-cell grid allocation

Use Q A-blocks each of dimension k, and p+1 B-blocks. Choose integers L_j>0 (j=1,...,p+1) such that
   Σ_j L_j=Q,    L_j≡Q−Q_0 mod q'.
These exist for all sufficiently large Q in the stated solution class: choose the smallest positive representative ℓ∈[1,q'] of Q−Q_0; the congruence implies Q−(p+1)ℓ is divisible by q'. For sufficiently large Q this is nonnegative. Distribute that number of q'-units among the p+1 entries as equally as possible. Thus every L_j>0 and L_j=Q/(p+1)+O(q') as Q grows with the fixed other parameters. In particular each Q_j:=Q−L_j tends to infinity and is positive.

Set B-block width
   m_j=(k Q_j+C)/q.
This is an integer because Q_j≡Q_0 mod q' and D divides C. For sufficiently large Q every m_j≥2. Summing gives Σ m_j=(k p Q+C(p+1))/q=b as claimed.

Partition the Q A rows into disjoint missing sets of sizes L_j, with the unique missing cell of each row in its assigned B column j. Put exactly ONE genuine point in every nonmissing cell (and none in missing cells), with W factors free, its A label in that A block, its B label in that B block. Thus each row owns p points, column j owns Q_j points, and total points r_0=pQ. No point is repeated or artificially given arbitrary mixed derivatives. Take all physical point parameters over the irreducible product of their actual factor spaces.

At this coordinate-block specialization, the sum of all pure affine tangents is the direct sum of their restrictions to the individual tensor cells W⊗A_i⊗B_j. Indeed the W directions stay in a point's own cell, the A direction can vary independently in any A summand (same W and B label), and the B direction independently in any B summand (same W and A label). For a nonmissing cell this is exactly one genuine own point, p−1 external B-direction fibers from its other row points, and Q_j−1 external A-direction fibers from its other column points. For a missing cell the p row points supply B-direction fibers and the Q_j column points A-direction fibers, with no common owner. These are literal physical directional fibers.

The precise local column count is
   p m_j+Q_j k+C K_{ij},
where K_{ij}=1 or 0 is the owner indicator. This follows from the p inclusive B fibers and Q_j inclusive A fibers and the one owner's W tangent contributions beyond their common radial line. In particular the one-owner count includes C=w−1, not w or w+1.

## 3. Actual lower rank

By construction q m_j−k Q_j=C. Therefore every nonmissing cell has exact perfect count
   p m_j+Q_j k+C=M k m_j.
Its inclusive radial count is p=(M−1)k−H with H=C+J_0 k. Apply the actual one-owner outside-coordinate theorem AOP-Certificate-OneOwner-OutsideCoordinate-GenuineMixedAllSignsExtension.md with H_0=C, J=J_0, n=k, m=m_j, e=0. Its support gate C≤M/2−1 and outside capacity J_0≤M−2(C+1) are precisely our hypotheses; h_0=0 means no n width restriction. Thus that local true mixed tangent rank is full. This uses the actual H=C owner graph and outside fill, not a mere projected packet.

Each missing cell has exact lower count
   p m_j+Q_j k=M k m_j−C.
Use the accepted projected directional packet theorem in the full natural radial density for an even physical core, namely AOP-Certificate-OutsideCoordinatePackets-ContinuousRadialDensity-Extension.md with its genuine active graph/packet dependencies. The old p pure W×A_i radial marks are independent (k≤p≤(M−1)k). Their B fibers give p m_j rows, and in their quotient the Q_j true A fibers have exact maximum, here independent because the total is lower. Thus this local rank is exactly its lower count, coker dimension C.

For each cell separately the stated rank condition is a nonempty actual Zariski open in precisely the local physical point-label parameters. Its pullback to the global product of all point parameters remains nonempty: for a nonmissing cell, row and column sets share only the designated own point, exactly the physical one-owner model whose other labels are independently selectable; for a missing cell these sets of owners are disjoint, giving the independently selectable projected packet model. No additional identification of distinct point parameters exists. Every projection onto the pertinent local parameter product is therefore surjective. The global parameter space is irreducible, so the finite intersection of all these pulled-back nonempty opens is nonempty. Hence the local ranks hold SIMULTANEOUSLY on the same actual pure points, despite shared labels across different cells.

There are exactly Q missing cells, one per A block. The old pure tangent rank is thus M a b−C Q. This equals its global expected column count r_0(a+b+C), since
   r_0(a+b+C)−Mab
     =Q[p(a+C)−q b]
     =−C Q.
Thus the r_0 actual affine tangents are independent in their expected dimensions.

## 4. One shared true point fills all missing cells

Introduce one additional genuinely pure point with W label w_*, arbitrary nonzero A label in the entire A space, and B label b_*=Σ_j b_{*,j} with independently selectable components in all physical B blocks. Consider ONLY its A-arm w_*⊗A⊗b_*; the other tangent directions need not be used.

For a missing cell (i,j), append the actual A-direction fiber labeled by (w_*, b_{*,j}) to that cell's old p B fibers and Q_j A fibers. Its column count increases by k≥C, and the very same genuine projected packet theorem gives full rank for the union of old B fibers and Q_j+1 actual A fibers (the old p radial density is unchanged). The resulting nonempty Zariski open in that cell's augmented local physical parameter space asserts surjectivity of the new fiber onto its C-dimensional old coker, when combined with the old independent-rank condition. This is still a genuine common open: the subcritical old-rank open and the supercritical augmented-rank open are both nonempty in the same irreducible local parameter product.

Include w_* and all b_{*,j} as physical parameters in the global product. The projection to any one missing cell's augmented local parameters is surjective, since old row and column points are disjoint there and the new W label and its B_j component are independently selectable. Though w_* is common to all missing cells and b_{*,j} may be shared by many rows, the finite intersection of their pulled-back nonempty opens, along with all previously stated nonmissing and missing rank opens, remains nonempty by irreducibility. Restrict further to nonzero new components if desired (also nonempty opens). Thus each missing cell receives its actual full coker supply from the SAME new point; no independent arbitrary choice of projected W labels is claimed.

Now quotient the full global space by the old pure tangent span. Its coker is exactly the direct sum of the Q missing cell cokers (every present cell already full). A velocity in A block i of the new point's A-arm has components only in that row. That row has exactly ONE missing cell; all other components vanish in the old coker. Its map onto the single remaining C-dimensional row coker is surjective by the just-proved augmented cell condition. Velocities in distinct A blocks are independently selectable. Therefore the single genuine new point's actual A-arm surjects onto the entire direct sum of all Q cokers. The r_0+1 pure affine tangents fill M a b. The new point need not be chosen independently for each row; the same physical point and common open were used.

## 5. Exact adjacent critical ranks and scope

Since a=kQ and k≥C, we have 0<CQ<a+b+C. The expected real rank is therefore
   R_*=Mab/(a+b+C)=r_0 + C Q/(a+b+C),
strictly between r_0 and r_0+1. The actual lower independent span and upper full span above prove the true critical floor and ceiling. Deleting points from the lower witness proves all smaller expected ranks independent, appending genuine points to the upper witness proves all larger ranks full. Thus these physical formats have the full expected secant dimension at every rank.

This is a genuinely nonperfect all-rank family with one shared extra point, including central aspects as noted. It is not a theorem for every integer pair a,b, every rational aspect, or odd W. Its local owner and projected packet dependencies are the exact cited actual mathematical proofs; no separate formal Lean verification, numerical sweep, or publication-priority claim is made.
