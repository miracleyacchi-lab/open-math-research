# Cyclic transfer with one pure normal per Gale coordinate
2026-12-04 JST. Paper-level partial results for `Arxiv.0805.3777.isGenericRank_of_le_critical` and R3.H3. The main advance is a uniform reduction in the regime where normal dimension is at least the tangent dimension. It has no global bound on the number of carries. No literature priority or official Lean acceptance is claimed.

## 1. Notation and exact statements
Work over C. Let 5<=a<=b<=c<=(a-1)(b-1), h=a+b-2, R=(a-1)(b-1), r=ceil(abc/(h+c)), K=ab-r, delta=K-h=R+1-r. In this document focus on delta>=h. Put k=r-c, q=floor(delta/h), w=delta-qh, B=k-cq. Then

    q>=1, 0<=w<h, k*h>=c*delta, B>=0, B*h>=c*w,
    2q+2<a, ceil(2delta/h)+2<=a.

Indeed k*h-c*delta=r(h+c)-abc>=0. Also K<=ab*h/(h+c), so q+1<=K/h<=ab/(a+2b-2)<a/2, and 2delta/h<a-2. In particular all the local witness labels used below fit (r>=2c>=2a). The conditions are not restrictions on the original formats in this regime.

**Theorem A (global cyclic reduction).** For generic ordered r pairs, choose k pure labels and c carry labels. Of the pure labels, give q distinct labels to each carry, and leave B pure labels for the residual stage. There exists a one-parameter Gale assignment such that, after exact row operations and passage to a regular limit, the pure stage has rank c*q*h on the c*delta carry variables. Its kernel is a direct sum of actual subspaces H_i of dimension w. The full original tangent span is obtained if the residual linear map from direct sum H_i to a sum of B spaces of dimension h is injective for some choice of its weights. No hypothesis on the total number c(q+1) of marked labels is needed. In particular, when w=0 the conjecture follows in this entire regime, for odd as well as even c.

**Theorem B (two-carry optimum).** In the same regime put L=ceil(2delta/h). Let J be the least positive integer j<=a-1 for which delta<=j(h-j-1). (Such j exists here.) If

    floor(c/2)*L + (c mod 2)*J <= k,

then the conjecture holds. The paired cluster with two carries and L pure labels is dimension-optimal: its quotient map is injective whenever 2delta<=Lh and L+2<=min(a,b,r), even for odd L. The odd leftover single carry is handled by the exact intersection formula. Theorem B's local proof also works outside delta>=h under the explicitly stated local conditions.

**Residual single-label rank.** In Theorem A, if 1<=ell and 2q+2+ell<=min(a,b,r), then restriction of H_i to the tangent quotient directions of ell distinct leftover pure labels has generic rank

    min(w, ell*(h-2q-ell-1)).

In particular ell=1 is always allowed in the critical range above if B>=1. This controls the actual residual spaces, not independently chosen random w-planes. It is not a simultaneous weighted independence theorem.

## 2. Gale quotient and the marked polynomial chart
For generic pairs (x_i,y_i) in A x B0 (B0 denotes the second vector space), let W=span(x_i⊗y_i), Q=(A⊗B0)/W, V=Q*. Then dim W=r, dim Q=K. Denote by D_i the image in Q of A⊗y_i+x_i⊗B0, and N_i=D_i^ann in V. For r<=R+1 the generic dimensions are dim D_i=h, dim N_i=delta: fix a pair and use the images of the remaining r-1 rank-one products in the complementary (a-1) by (b-1) rectangle. Since simple products span the rectangle, independent images exist up to its dimension, and a nonzero minor gives a nonempty open condition. The same reasoning shows W independent. Intersect the finitely many open conditions in the irreducible affine pair space.

For a full rank r by k Gale matrix G with rows g_i and any surjection Z:C^r->C^c with kernel im G, write z_i=Z(e_i). Third derivatives span W⊗C^c. Modulo this space, the derivative is the map direct sum D_i -> Q⊗C^c, (d_i) -> sum d_i⊗z_i. Its kernel corresponds under 1⊗G to the annihilator of E=sum_i N_i⊗g_i in Q⊗C^k, so

    dim tangent span = rc+rh-kK+dim E = abc-r*delta+dim E.

Take the k pure g_j to be coordinate vectors e_j. Each of the c remaining labels is a carry with arbitrary weights t_{ji} in the pure coordinates. Since the pure sum is the direct sum of N_j, E has dimension r*delta exactly when the map

    Phi: direct sum_{carry i} N_i -> direct sum_{pure j} V/N_j,
         (F_i) -> (sum_i t_{ji} F_i mod N_j)_j

is injective. Identify V/N_j with D_j* by restriction. G automatically has rank k. Full tangent span implies dominance of the polynomial map summing r simple tensors (full derivative, hence dominant over C); a dominant constructible image contains a nonempty Zariski open subset. Dimension counting gives the opposite lower rank bound r. These facts connect the paper result to generic rank, not merely border rank.

We use the following chart, reproved here so no prior unverified weighted-rank result is required. For any selected s<=min(a,b,r) labels put x_i=e_i,y_i=f_i (s distinct diagonal cells). For the remaining r-s labels use moment pairs ((U_p^t)_p,(V_q^t)_q), t=0,...,r-s-1. Choose U_p,V_q nonzero with all lambda_pq=U_p V_q distinct; for example U_p=2^p,V_q=2^(a*q), with zero-based indices. Delete the s diagonal marks and call the remaining coordinate set Omega. The annihilator W^ann consists of forms zero on the marks and satisfying r-s Vandermonde moment equations on Omega. These equations are independent. The map

    H(z), deg H<K  ->  F_pq = H(lambda_pq) / product_{mu in Omega,mu!=lambda_pq}(lambda_pq-mu)

on Omega, with zero on the marks, is an isomorphism to W^ann. This is the leading-coefficient identity for Lagrange interpolation: the moment exponents are at most (K-1)+(r-s-1)=|Omega|-2. Evaluation is injective and dimensions agree; r=s means no moment constraints. For a marked label i the extra tangent constraints are exactly the h unmarked row/column cells C_i. Let P_i(z)=product_{(p,q) in C_i}(z-lambda_pq). Thus N_i=P_i*C[z]_{<delta}; D_i is evaluation at C_i, with nonzero coordinate multipliers common to all labels. The root sets C_i,C_j intersect in exactly two cross cells (i,j),(j,i), and no three distinct C_i share a cell. Here and below all uses of a chart are existence witnesses for open rank conditions, not assumptions that the actual generic labels are diagonal. For arbitrary generic pairs the same rank conditions are open since bases of W^ann, N_i and D_i may be computed by rational pivot charts. Finitely many nonempty open conditions hold together even if their local witnesses differ.

## 3. Exact cyclic row transfer (no total label bound)
Index carry labels by i modulo c, c>=2. Give each carry i a disjoint q-element pure group S_i. For pure j in S_i use weights t_{j,i}=1 and t_{j,i+1}=eps*t_j, with pairwise distinct nonzero t_j within each group, all other weights zero. (Unused pure bins are not assigned these weights.) For two distinct labels j,l define the cross directions v_{jl}=[x_j⊗y_l] and v_{lj}=[x_l⊗y_j] in Q. Both are in D_j intersect D_l. Within each D_j choose a basis containing the 2q cross directions with the other labels in S_i and carry i. Such directions are generically independent: specialize the q+1 labels to distinct diagonal marks and use the independent evaluations at the h nodes C_j of section 2. For all the relevant bases this is a finite intersection of nonempty opens. Extend the prescribed vectors to a basis; the proof does not depend on the choice of complementary basis vectors.

The pure equations in group S_i are evaluations of F_i+eps*t_j F_{i+1} on these bases. For each pair j,l in S_i, the two evaluations of each cross direction have identical primary term F_i(v). Keep one equation and replace the other by their difference divided by eps. Its transfer term is (t_l-t_j) F_{i+1}(v). For each j in S_i the two cross directions with carry i are annihilated by F_i in N_i, so their equations can be divided by eps to give t_j F_{i+1}(v). All divisions are performed at eps!=0; the new equations extend regularly to zero. These row operations preserve the kernel and, equivalently, rank at every nonzero eps. The count of transfer rows is q(q-1)+2q=q(q+1). The count of remaining primary rows is qh-q(q+1). At eps=0 the latter constrain only F_i and the former only F_{i+1}. In particular the primary rows span exactly the restriction of all D_j (j in S_i) to N_i, because the omitted rows were duplicates or zero there.

For each carry i separately, the limit constraints on F_i consist of primary evaluations on all D_j in S_i and transfer evaluations at all cross directions of distinct labels in S_{i-1} union {carry i-1}. There are exactly qh rows after the described removal. Specialize just these 2q+2 distinct labels (S_i,S_{i-1}, carry i, carry i-1) to distinct diagonal marks as in section 2. This is permitted by the arithmetic in section 1, regardless of c. The primary node union outside C_i has size

    qh - q(q-1) - 2q = qh-q(q+1).

The transfer node set has q(q+1) cells, all internal off-diagonal cells of the predecessor's q+1 marks. These cells are disjoint from the primary nodes and from C_i. Thus all qh constraints reduce to evaluations of a polynomial of degree <delta at qh distinct nodes, multiplied by nonzero P_i and interpolation weights. Because delta>=qh, they are independent. This establishes the relevant combined rank condition for each i on a nonempty open in the common full r-pair space. Intersecting these opens proves the simultaneous result with no total-label bound. Note that we have not required every group's diagonal chart to hold at the same point; only its intrinsic rank condition must hold there.

Write H_i for the subspace of N_i cut out by these qh constraints (primary and predecessor transfer). Its generic dimension is delta-qh=w. At eps=0 the pure rows have rank cqh and kernel direct sum H_i. For the B leftover pure bins, choose arbitrary weights lambda_{ji} independent of eps. Restrict their equations to the limit kernel; the map is

    Psi: direct sum H_i -> direct sum_{j leftover} D_j*,
         (F_i) -> ((sum_i lambda_{ji} F_i)|_{D_j})_j.        (1)

If Psi is injective the complete row-reduced map is injective at zero, so its nonzero minor remains nonzero for some eps!=0. This proves Theorem A, including w=0, and yields the unconditional rank bound dim tangent span>=abc-c*w (take arbitrary zero leftover weights). All actual matrix pairs and their quotients are retained in (1). The residual dimension inequality B*h>=c*w is necessary for injectivity, but is not yet proved sufficient. The construction applies to all critical formats with delta>=h; it does not solve the delta<h region, which requires separate techniques.

### Additional intrinsic structure of H_i
For ell leftover labels consider their D_j directions simultaneously. The H_i forms already annihilate the cross directions between each such label and the q+1 marks S_i union {carry i}; each extra D_j therefore loses 2(q+1) rows. Furthermore each pair of extra D_j shares two cross directions. These prescribed vectors are generically independent within each D_j: witness the 2q+2+ell selected labels in the diagonal chart, where all required directions are distinct evaluations. After deletion of zero rows and duplicate copies, at most ell*h-2ell(q+1)-ell(ell-1)=ell(h-2q-ell-1) independent equations remain on H_i. In the same diagonal witness, H_i consists of P_i times a polynomial with qh known distinct additional roots (section 3). The union of extra row/column root sets outside those prescribed roots and C_i has exactly that count: intersections with its own q+1 marks and mutual overlaps are the specified cross cells, and predecessor internal cross cells do not meet extra labels. Evaluation of the residual degree <w polynomial on these nodes achieves the bound. The rank equals min(w,ell(h-2q-ell-1)) generically. The ell>=1 condition requires enough labels for the local witness and enough leftover bins. This provides real restrictions on any proposed sparse weight pattern; it is not a proof of general simultaneous injection.

## 4. Dimension-optimal pair clusters, including odd bin count
Take two carries A,B and L pure bins, with L+2<=min(a,b,r), 2delta<=Lh. Mark only these L+2 labels diagonally, and use the chart of section 2. Let P_A,P_B be their normal polynomials, and f,g polynomials of degree <delta. Assign the carry weights (1,t_j) to the L bins, with t_j nonzero pairwise distinct. The kernel equations are

    P_A(x) f(x) + t_j P_B(x) g(x)=0   for x in C_j.

At the two cross roots of any pure-pure pair, both P_A,P_B are nonzero, and the two equations with distinct t_j force both f,g to vanish there. At pure-A cross roots, g vanishes, and at pure-B cross roots, f vanishes. Hence each f,g is divisible by exactly the indicated product of L(L-1)+2L=L(L+1) distinct forced root factors (possibly it has additional roots). If delta<=L(L+1), this proves injectivity already.

Otherwise put d=delta-L(L+1)>0 and factor out those forced factors from f and g. For each marked label J, let E_J(z) be its monic polynomial of remaining external roots, i.e. the roots in C_J not at any cross cell with another marked label. There are M=h-2(L+1) such roots per label. All these external root sets are pairwise disjoint. On the remaining pure-bin nodes the equations reduce to

    E_A(x) f'(x) + t_j E_B(x) g'(x)=0,   deg f',deg g'<d,
    x a root of E_j.                                      (2)

Indeed P_A times the forced factor of f and P_B times the forced factor of g have the same factor from every pure-pure cross pair, every pure-carry cross pair, and the A-B cross pair. This common factor is nonzero at external nodes and can be canceled. The dimension hypothesis gives 2d<=L*M. In particular M>0 in the present case.

If L=2u, take u bins with t_j tending to zero, u with t_j tending to infinity (divide those rows by t_j first). Choose t_j distinct and nonzero for finite parameter. The limiting constraints in (2) are separate evaluations of f',g' at uM distinct nodes, with nonzero coefficients. Since d<=uM, they are injective. This proves a nonzero minor for some finite weights.

If L=2u+1, use u low-weight bins and u high-weight bins as above and one central bin with t=1. If d<=uM the same proof suffices. Otherwise put ell=d-uM>0. The pure limiting rows force f' divisible by the product of E_j over the low group and g' by the product over the high group. The remaining f'',g'' have degree <ell. The inequality is now 2ell<=M. At the M central external nodes the equation has coefficients E_A times the low group's E_j product, and E_B times the high group's product, respectively.

Choose the U,V for A and the u low-group marks proportional to a positive parameter tau, and the U,V for B and the u high-group marks proportional to tau^{-1}. All U,V for the central mark and the unmarked row/column indices are positive fixed constants. Take constants with distinct products (e.g. distinct exponent sums of powers of 2), so except finitely many positive tau all actual products are distinct. Each external root of the low-mark polynomials tends to zero: it is a product of a low mark's U or V with an unmarked index's constant. Each high-mark external root tends to infinity. Central nodes remain fixed, positive and distinct. The low coefficient in the central equation tends to z^{(u+1)M}. Normalize the high coefficient by its nonzero product of negative roots; it tends to 1. This normalization is a nonzero rescaling of the associated polynomial variables for finite tau. In the normalized limit the central matrix evaluates monomials of degrees 0,...,ell-1 and (u+1)M,...,(u+1)M+ell-1. These exponents are distinct, and the evaluation has rank 2ell at M distinct positive nodes. Proof: a nonzero real linear combination of t distinct powers has at most t-1 distinct positive roots by dividing by the lowest power and applying Rolle's theorem inductively; a complex dependence would have a nonzero real or imaginary dependence. Hence any 2ell such nodes give an invertible matrix. This proves injectivity for some sufficiently small finite tau, followed by sufficiently small finite weight parameter in (2). No singular interpolation map is used in taking this coefficient limit. All products are distinct for the actual witness.

The rank condition of the paired quotient map is open in the common r-pair space and fixed weights may be chosen from the witness. Thus any disjoint collection of pairs of carries, each with its own L pure bins, works simultaneously on the intersection of the corresponding opens. Here the dimension lower bound Lh>=2delta is exactly attained as a sufficient condition for the two-carry construction, including odd L.

## 5. One remaining carry and global assembly
For a single carry with j bins, the kernel is the intersection of its N with the j pure normals. For s=j+1<=a<=b generic labels, their common matrix tangent annihilator after imposing their own equations is the dual of the rectangle of size (a-s)(b-s) (quotient both axes by the spans of the selected vectors). The remaining r-s product evaluations are generically independent up to that dimension since products span this rectangle. Therefore the normal intersection dimension is exactly

    max(0,(a-s)(b-s)-(r-s))=max(0,delta-j(h-j-1)).

With s=a the common space is zero, so J as in section 1 exists. A singleton with J bins is injective. In Theorem B allocate floor(c/2) paired clusters and, if c odd, one singleton. The budget in the theorem gives disjoint sets of pure bins; the unused bins' pure normal summands pose no problem. For each cluster the actual quotient rank is an open condition on the common ordered r-pair parameter space. Intersect these opens, assign each carry weights supported in its own cluster, and use section 2. This proves the asserted generic rank without assuming any independence of arbitrary normal planes.

## 6. What remains and why it is not just another special family
Theorem A reduces EVERY critical format with delta>=h, without a divisibility or global mark assumption, to the residual simultaneous interpolation (1) of dimension c*w, w<h. It proves the whole region only if we also prove that for these actual H_i, B*h>=c*w implies injection for some weights. The single-label rank result is insufficient for this. In particular, no independence assertion for arbitrary H_i or for arbitrary abstract w-planes is being assumed. Theorem B handles some rounding cases but its disjoint paired budgets need not fit when w>0. Example: (5,8,8), r=17, delta=12, h=11, q=1,w=1,k=9,B=1. Theorem B would need four 3-bin pairs (12>9). The new reduction gives an 8-variable residual with 11 rows; an exact finite-field test succeeds, but no uniform proof of this residual phenomenon is obtained. More challenging perfect cases also occur (see target_scan and residual logs); finite evidence is not a general theorem.

The source target is the public Formal Conjectures documentation, which states 3<=a<=b<=c<=R with exception (3,2p+1,2p+1), expected rank ceiling. This paper works on a>=5 and delta>=h. The R3.H3 conditions used in the comparison are from the previous saved TARGET.md, not a fresh official checker. The two-carry result overlaps pencil cases, especially even c; do not count these as novel solved problems. The global residual reduction and arbitrary cycle without total mark bound are the principal mathematical advances. Literature priority unverified. Lean file contains only supporting candidate lemmas and is not compiled; full geometry and official one-file target remain open. No GitHub access or updates, in accordance with the explicit pause.
