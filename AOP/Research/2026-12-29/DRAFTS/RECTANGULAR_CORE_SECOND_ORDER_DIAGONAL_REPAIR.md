# Second-order diagonal repair of actual tangent quotient ranks: infinite full rectangular core family

Characteristic zero mathematical proof. Pending independent audit. This is a further explicit pure-mark deformation beyond unit first-order repair, with a double deficit and genuine second-order transfer. It establishes a new infinite partial-relation family, not every remainder.

## 1. Exact family and initial core

Let c=4, n=4m, integer m≥3. Full (c,n,2) core has h=(c−1)(n−1)=12m−3, q0=cn=16m, S0=c+n−1=4m+3. Set e=6m−1, k=8m+1, t=k−e=2m+2. Indeed k=ceil(e q0/h): the room slack k h−e q0 is 4m−3, nonnegative and less than h. We use exactly k active label rows β_i∈C^e, all subsets of at most e independent, all inactive β rows zero.

As in the unit-deficit note, start with q0 grid pure marks p_i=(E_i,t_i E_i) with nonzero pairwise distinct free scalar parameters t_i. The independent marked span is graph of D E_i=t_i E_i. Quotient tangent U_i is exactly the row and column of i, dimension S0; conormal L_i has basis outside these. Coordinate cell q sees I_q, its active owners outside its row/column, and N_q=|I_q|. Initial weighted rank on coordinate q is min(N_q,e), with kernel dimension N_q−e if positive and cokernel dimension e−N_q if positive. The weighted linear map is the coordinate direct sum.

Use zero-based indices. High row 0 has degree 2m+1, using columns 1,...,2m+1. High column 0 has degree 3, using all three low rows 1,2,3. In each other column, supply exactly 2 total active labels: in columns 1,...,2m+1 add one low-row label, and in columns 2m+2,...,4m−1 add two low-row labels. Assign those low-row demands cyclically through the three low rows: each column of demand 1 uses the next row in the cycle, a demand 2 uses the next two distinct rows. There are (2m+1)+2(2m−2)=6m−3 low-column demand positions, divisible by 3, so each low row gets 2m−1 from these positions and one from col0, total degree 2m. Thus the grid contains exactly k=8m+1 labels. All columns except0 have degree2.

For any q, e−N_q=rowload(q)+colload(q)−1_active(q)−t. Hence:
- high-high q0=(0,0) is inactive with double deficit 2;
- high-row low-column inactive q=(0,b), b>2m+1, has deficit1; their count is 2m−2;
- high-col low-row cells are all active and neutral;
- every low-low active cell is surplus1, every low-low inactive cell neutral;
- high-row low-column active cells are neutral.

Match each unit-deficit q=(0,b), b>2m+1, to one of the two low-row active cells p=(a,b) in its column; they are distinct surplus sources. Among the untouched low-row active cells in columns 1,...,2m+1 there are exactly 2m+1 cells, one per column. By pigeonhole among three low rows, at least one low row contains two such cells (m≥3). Choose two p1=(a*,b1), p2=(a*,b2) there (b1≠b2, both in 1,...,2m+1); reserve them for the double deficit q0. All sources are distinct, each has initial kernel dimension one. Other surplus sources are not needed.

## 2. Actual simultaneous mark deformation to order two

Move each inactive unit deficit q=(0,b) toward its matched low-row p=(a,b) in the A coordinate by ε² (binary t_q fixed). Move the inactive double deficit q0=(0,0) by a genuine product change in both of its first two factors:

e_0 in A ↦ e_0+ε e_{a*},
e_0 in B ↦ e_0+ε(e_{b1}+e_{b2}),

again binary t_q0 fixed. Its first-order first-binary component is the sum of E_{a*,0}, E_{0,b1}, E_{0,b2}; the second-order component is E_{p1}+E_{p2}. All other marks, including every active owner, stay fixed.

Write the first-binary matrix of all moving marks as X=I+ε X1+ε² X2. The only column of X1 is q0, and its output coordinates a*,0 and 0,b1 and 0,b2 are distinct from q0; hence X1²=0. Y=D+ε Y1+ε²Y2 is the second-binary matrix; Y_j=t_source X_j in each moving column, so Y1 X1=0 as well. Consequently the actual marked graph operator has expansion

Y X^{-1} = D + ε(Y1−DX1) + ε²(Y2−DX2) + O(ε³).

In the first-order term, the only nonzero entries map q0 to its three adjacent neutral cells listed above (each with coefficient t_q0−t_target). In the second-order term, each unit deficit q maps to its matched p and q0 maps to p1,p2, all with coefficient t_q−t_p. There are no cross terms missing, since X1²=Y1X1=0. X remains invertible near zero.

As all active owner marks are fixed, their tangent quotient columns are precisely the original actual tangent columns evaluated using Y−(moving graph)X. Choose their conormal basis by keeping the covector coefficients on outside-row/column coordinates fixed and solving all tangent equations on initial tangent row/column pivots (nonzero at ε=0). The first-order coefficient for a conormal row initially e_p can be nonzero only if p is one of the graph derivative's target coordinates; that is the same differentiated formula as in the unit-deficit proof. All graph first-order targets are neutral cells, whereas the initial kernel of the entire weighted matrix is supported on the low-low active surplus cells. Therefore the first derivative A1 of the weighted map vanishes ON THE INITIAL KERNEL (in the full output space, not only modulo the initial image).

For every source surplus cell p, each conormal row initially e_p thus has zero first derivative. Its second-order contribution follows by differentiating the defining tangent equations to order two: terms involving products of first-order covector and tangent derivatives vanish for this row. For an inactive q with graph order-two entry at (p,q), the covector row of active owner i has the coefficient at q precisely

γ_iq=(t_q−t_p)/(t_i−t_q)

if i∈I_p\I_q, and zero otherwise (q is a tangent coordinate of i, p a free conormal coordinate, and i is not q). This is the only such induced contribution from that order-two graph entry. After weighting by β_i, the map on the initial relation kernel at p to cokernel at q is

Σ_{i∈I_p\I_q} θ_i β_i γ_iq modulo span(β_i : i∈I_q),

where θ is its source relation. Therefore on the initial kernel, the order-two induced map has exactly the previously assigned source-to-target edges, with no cross effects and A1|ker=0. The source kernels are one-dimensional, all assigned sources distinct, and each source has precisely its one designated target (the double target has two distinct sources). Thus the map is block diagonal by target from the chosen source lines.

## 3. Exact rank of every target block

For any surplus source p, |I_p|=e+1. By genericity of β (every e-subset independent) the unique relation line in its initial weighted block has every coefficient θ_i≠0 (otherwise ≤e rows would be dependent). In each unit-deficit q target, |I_q|=e−1. Choose any owner i0∈I_p\I_q (there are at least2), with θ_i0≠0 and class β_i0 nonzero modulo span β_{I_q}. To prove the target contribution nonzero, specialize t_q toward t_i0, keeping other active scalar values distinct, and multiply by t_i0−t_q. The unique pole has nonzero residue: numerator t_q−t_p tends to t_i0−t_p≠0 because i0∈I_p and i0≠p. This is a proof that the one-dimensional matrix entry is a nonzero rational function of the free t parameters, hence nonzero at valid choices away from all collisions.

For the double target q0=(0,0), take sources p1,p2 as in §1. The two active owner labels i1=(0,b2), i2=(0,b1) are in I_{p1}\I_q0 and I_{p2}\I_q0 respectively, but not in the other source set (they share its column). They are distinct and outside I_q0; |I_q0|=e−2, so their β classes are independent in the target cokernel. Hold t_q0=T fixed and let t_{i1}=T+δ a1 and t_{i2}=T+δ a2 with a1,a2 nonzero distinct; keep other active t values away from T, including t_{p1},t_{p2}. Multiplying the two-column target block by δ yields limiting columns respectively nonzero multiples of β_i1 and β_i2 modulo span β_I_q0; in the other source column each of those owners is absent. Nonzero follows from the source θ coefficient and t_q0−t_p nonzero. Thus its 2×2 determinant is a nonzero rational function in the t variables.

These individual target proofs need not have simultaneous pole specializations. They prove nonempty open rank conditions for the individual target determinants on the SAME irreducible full scalar parameter space. The induced order-two matrix is block diagonal by target with disjoint source lines and no other dependencies, so intersect those finitely many nonempty opens and require all t values finite, pairwise distinct, nonzero. At these genuine values every target block is full, so the induced order-two map from the initial kernel onto the whole cokernel has maximal output rank. This use of common opens is justified by exact target block support, not by assuming unrelated degenerations on shared matrix columns combine.

## 4. Second-order rank repair really implies full weighted core rank

For the now fixed valid t values, the actual conormal map A(ε) is regular near zero. Split initial source into kernel and a complement, target into initial image and cokernel, with the complement→image block invertible at zero. Eliminate that block for ε small. Since A1 annihilates the entire initial kernel, both first-order blocks out of that kernel vanish. Hence the order-two coefficient of the remaining kernel→cokernel Schur complement is exactly the induced order-two map computed above: the possible Schur product correction C1 A0^{-1} B1 vanishes as B1=0. That coefficient spans the cokernel, so a full target minor of A(ε) has nonzero leading term at twice the cokernel dimension, times the nonzero original invertible block determinant. At a genuine finite nonzero ε we have full rank e q0, with all required pure marks and tangent-quotient pivots still valid by open conditions. No modal estimate or abstract uninstantiated perturbation is used.

The partial e-slot witness uses exactly k=ceil(e q0/h) active labels, and the previous general singular h-tail extension (using e selected owners per h-tail block) attaches arbitrary later tails. Any core weighted full h-slot witness and this partial one can be transported to one generic original pure-marker tuple as needed by nonempty opens and permutations; their relation matrices need not be the same.

## 5. This family is outside previous sufficient conditions

For m≥3, floor(q0/S0)=3 and k=8m+1>3t=6m+6, so the primal-group test fails. Coarse projection test has C=q0−k=8m−1, h−e=6m−2. With c=4,n=4m, the floor bound is floor(4m(6m−2)/(4m−1))=6m−1, hence L_C=2m and cL_C=8m>C. With swapped c=4m,n=4, floor(4(6m−2)/3)=8m−3, so L_C=2 and cL_C=8m>C. The initial double deficit also lies outside the unit-deficit repair theorem. Thus this is a genuine new infinite symbolic partial e family.

For arbitrary large base dimensions containing this core with S−S0 divisible by h, fixed rank r=N−S−h and last vector dimension d such that ell=r−d≡e mod h and hr≥ell q, the expected rank follows by the proven arbitrary singular block extensions and full/partial grouping. The full AOP conjecture remains unproved.


## Addendum: arbitrarily many high-row and high-column dimensions, one high cell each

The c=4,j=2 family above extends to ANY integers c≥4, 2≤j≤c−2, m≥c (now c is variable and j is a parameter, unrelated to label indices). Let n=c m, h=(c−1)(c m−1), q0=c²m, S0=c m+c−1. Set k=j c m+1, t=j m+j, e=k−t=j(c−1)m−j+1. Then k h−e q0=(j−1)c m−c+1 lies in [0,h), so k=ceil(e q0/h). Also 1≤e<h. Balanced degrees are one high row of degree R=j m+1 and other c−1 rows of degree R−1=j m, and one high column of degree C=j+1 and other n−1 columns of degree C−1=j. Note R+C=t+2.

Use zero-based indices. Set high row0 active in cols 1,...,j m+1. All other low columns need total degree j. Hence assign low-row demand j−1 in those high-row-active columns, and j in the remaining low columns. Process the former columns first, then the latter, assigning demands cyclically through the c−1 low rows (each demand≤c−2, no duplicate within a column). The total demand positions equal j(c−1)m−(j+1). Thus exactly c−j−2 low rows acquire j m positions, and the other j+1 rows acquire j m−1. Assign high col0 to precisely these latter j+1 rows. Now every low row has total degree j m and the grid has exactly k active labels, as required. All high-high and mixed-degree deficits are inactive: q00 double deficit, the high-row/low-col inactive labels have unit deficits, as do the low-row/high-col inactive labels. Surplus cells are exactly the active low-low cells and each has surplus1; all other cells neutral.

Reserve one active low-low cell in a high-row-active column of each of the c−j−2 inactive low-row/high-col deficits' rows: such a cell exists in every low row because the first (j−1)(j m+1) cyclic demand positions cover all c−1 rows. Match each high-row/low-col inactive deficit to an active low-low cell in its own column, arbitrary among its j low-row marks; these matches use no reserved high-row-active columns and are distinct. Among the remaining untouched low-low cells in high-row-active columns there are (j−1)(j m+1)−(c−j−2) total, which exceeds c−1 because j≥2 and m≥c. Hence choose two in one low row, with distinct columns b1,b2, for the double deficit q00. All sources are distinct and surplus1.

The preceding second-order proof is unchanged: move each unit deficit in its A or B factor at order ε² toward its assigned adjacent surplus; move q00 at order ε in A toward the common reserved low row and at order ε in B toward both reserved low columns. Its first-order target coordinates (low row, high col) and (high row, reserved low cols) have no kernel (the latter are active neutral; the former is neutral or unit deficient, never surplus). X1²=Y1X1=0, A1 annihilates the initial kernel. Thus the actual second-order transfer is exactly along the assigned edges. The double target has pole-exclusive distinct owners i1=(0,b2), i2=(0,b1), active and in the indicated source sets but not the other; all target determinants nonzero opens as before, yielding full rank. No extra simultaneous-pole assertion is needed. This includes c4,j2,m≥4 and much broader families.

The primal test again fails: floor(q0/S0)=c−1 for m≥c, and k−(c−1)t=j(m−c+1)+1>0. The sign-specific coarse support test uses C0=q0−k=(c−j)c m−1 and h−e=(c−j)((c−1)m−1). In orientation c,n=cm, floor(n(h−e)/(n−1))=(c−j)(c−1)m−1, because floor((h−e)/(cm−1))=c−j−1. Thus L_C=(c−j)m and cL_C=(c−j)c m=C0+1. Swapped orientation gives floor(c(h−e)/(c−1))=(c−j)c m−(c−j)−1, so L_C=c−j and again nL_C=C0+1. Hence both earlier tests fail. New infinite partial e family for general c,j and every m≥c, with arbitrary h-tail extensions as previously stated.