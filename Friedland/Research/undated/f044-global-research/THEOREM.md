# F-044-global — Gale differential rigidity and generic spanning of all matrix annihilator spaces

2026-12-02 JST. Paper-level mathematical results (M) and exact finite regression checks (C); no new Lean kernel verification; the original Friedland conjecture remains open. No claim of novelty relative to the literature or overlapping previous rank-band proofs. The proofs below do not require the earlier unformalized marked-tangent theorems.

## 1. General framework and differential rigidity

Let a,b>=4, 3<=r<=(a-1)(b-1), and choose r generic pairs x_i in C^a, y_i in C^b. Write V for the bilinear forms M such that M(x_i,y_i)=0 for every i. Put B=(a-1)(b-1), d=ab-r, s=a+b-2, q=d-s=B+1-r. For N_i={M in V: M(x_i,-)=M(-,y_i)=0}, generic dimensions are dim V=d and dim N_i=q. Indeed rank-one evaluations span the whole dual of any fixed space of bilinear forms; independent generic evaluations have maximal rank. For N_i, quotient out x_i and y_i first, leaving B entries and r-1 other scalar conditions. These open conditions hold simultaneously.

For any h>=1 let G be an h-by-r matrix of generic entries and Phi_G: direct_sum N_i -> V^h be (M_i) -> (sum_i G_ji M_i)_j. At a maximal-rank point of G, every K=(M_i) in ker Phi_G and L=(L_j) in its left kernel satisfy

    L_j(M_i)=0 for ALL i,j.

Proof: a locally invertible maximal minor extends a kernel vector locally as a differentiable section. Differentiate Phi_G K=0 in the single entry G_ji and pair with L. The term with derivative of K vanishes. The derivative of the map is exactly M_i in component j. Consequently, for W=span_i pi_i(ker Phi_G), where pi_i is the projection to N_i,

    W^h subseteq im Phi_G,  ker Phi_G^T subseteq (W^perp)^h.

In particular, if hd>=rq and ker Phi_G is nonzero, W is a proper subspace of V. This is an identity at generic maximal rank, not at an arbitrary deficient specialization.

When c<=r and h=r-c, take G with row space ker Z, where Z has the r third-factor vectors as columns and rank c. The annihilator of the actual r-term tensor tangent is precisely ker Phi_G: the third-factor variations require a map H:C^c->V, and the other variations require H(z_i) in N_i. A tuple is the evaluation of such a map iff it annihilates ker Z. Thus f(r)=abc-dim ker Phi_G. Every full-row-rank G is the kernel-basis matrix of some Z of rank c, and generic G and Z induce generic points of the corresponding Grassmannians. Hence this is an exact generic tangent-rank equivalence, not a relaxation to unrelated random subspaces.

## 2. All-dimensional q=1 line-spanning theorem

For all a,b>=4 at r=B, d=a+b-1, the r generic lines N_i span V. In fact every subset of d lines is independent.

### 2.1 Grid and border coordinates

By transposition assume A=a-1<=B'=b-1, with A,B'>=3. For this proof r=A B', d=A+B'+1. Use indices 1<=i<=A,1<=j<=B', plus border coordinate 0. Set x_ij=e_i+alpha_ij e_0, y_ij=f_j+beta_ij f_0, with all alpha entries distinct within each row and all beta entries distinct within each column. Their products are independent: in the positive-coordinate A-by-B' rectangle each has its own coordinate cell. V is parametrized by its border (H00,U_l=H_l0,V_k=H_0k), since each scalar equation solves for H_lk:

    H_lk = -alpha_lk V_k - beta_lk U_l - alpha_lk beta_lk H00.

For the marked pair (u,v), the equations H(x_uv,-)=H(-,y_uv)=0 give U_l=-alpha_lv H00, V_k=-beta_uk H00. To see this, the two equations at border coordinate 0 give U_u=-alpha_uv H00 and V_v=-beta_uv H00. Substitution in the other row and column equations gives (alpha_uv-alpha_uk)(V_k+beta_uk H00)=0 and (beta_uv-beta_lv)(U_l+alpha_lv H00)=0. The distinctness assumptions suffice. Hence N_uv is the line represented, with H00=1, by the border vector n_uv=(1,-alpha_col(v),-beta_row(u)). All dimensions are as expected, not enlarged by the specialization.

For generic alpha,beta, the initial span has dimension d0=1+min(A,B'-1)+min(B',A-1). Indeed, differences between vectors in a common row or column give exactly the two independent border difference spaces Delta_alpha and Delta_beta, and one vector has first coordinate 1. The quotient by this span can thus be identified, on the zero-H00 hyperplane, with C^A/Delta_alpha plus C^B'/Delta_beta. For A<B', the first quotient is zero. For A=B', both quotients have dimension one.

### 2.2 Actual first derivative on two-row cycles

Fix two distinct positive rows i,p. Vary only the first factors of row i, by x_ij(eps)=x_ij+eps t_j e_p. The normalized line representatives n_uv(eps) are rational functions regular near eps=0: the scalar constraints, two factor-annihilation constraints, and H00=1 have a unique solution at zero and on an open neighborhood. More precisely the unnormalized nullspace always has dimension at least one (the B' A-dimensional quotient by the two factor directions, with r-1 remaining evaluations), so a nonzero maximal minor at zero ensures exactly one-dimensional nullspace and valid normalization nearby. The scalar constraints still make the border a coordinate chart for V. Thus actual derivatives of these normalized lines can be computed by differentiating the equations.

Write u_j=alpha_ij, v_j=alpha_pj. For a vector gamma of length B' with sum gamma_j=0, form the initial relation (a cycle) C(gamma)=sum_j gamma_j(n_ij-n_pj)=0. Under the perturbation,

    dot C has H00=0 and U=0,
    (dot C)_V,k=(beta_ik-beta_pk) sum_(j!=k) gamma_j (v_j-v_k)(t_j-t_k)/(u_j-u_k).

Verification, including signs: differentiate only the point (i,j), first with t_j=1. At fixed normalized H_s, differentiation of scalar equations contributes -H_s(e_p,y_ij) at the cell (i,j) and zero elsewhere. For s=(l,j) in column j, the only U change is dot U_i=alpha_pj, independent of l (including s=(i,j)); hence U changes cancel for any relation whose column sums vanish. For s=(i,k), k!=j, the only V change is dot V_j=(beta_ij-beta_pj)(alpha_pj-alpha_pk)/(alpha_ik-alpha_ij). For s=(i,j), the changes at k!=j are dot V_k=(beta_ik-beta_pk)(alpha_pj-alpha_pk)/(alpha_ij-alpha_ik), and dot V_j=0. The other s have no V change. These equations follow by differentiating H_s(x_s,-)=0 and H_s(-,y_s)=0 and substituting the differentiated scalar equation above. Multiply by t_j and sum all j, yielding the displayed formula. For arbitrary initial relations with zero column sums, every x-perturbation contributes zero to U. By transposition every y-perturbation contributes zero to V for relations with zero row sums. The transposed perturbation in a single column contributes zero to U of cycles whose coefficients in that column are all zero.

Take t_j=v_j. Define the skew-symmetric B'-by-B' matrix S with diagonal zero and S_kj=(v_j-v_k)^2/(u_j-u_k) for j!=k. Then dot C_V=diag(beta_i-beta_p) S gamma.

### 2.3 Skew matrix rank on the sum-zero hyperplane, all sizes

For arbitrary size m>=3, generic distinct u_j and generic v_j, S has rank m if m is even and m-1 if odd, and its restriction to sum gamma_j=0 is injective. Proof: pair indices (1,2),(3,4), etc.; set u_(2l-1)=l, u_(2l)=l+epsilon, and choose all v_j distinct. Multiplication of S by epsilon gives a limit consisting of invertible 2-by-2 skew blocks, with one zero coordinate if m odd. The limit is injective on the sum-zero hyperplane even in the odd case, since its only kernel vector is the remaining coordinate vector. Nonzero minors persist for generic nodes, proving the assertions. For odd m, the image of that restriction is im S, and it does not contain the all-ones vector: the one-dimensional kernel of S is not in the sum-zero hyperplane, and im S is its orthogonal hyperplane. For even m, the restriction has codimension-one image; no claim of its containing/excluding ones is needed, though skew invertibility implies it contains ones.

### 2.4 Rectangular case A<B'

The generic initial U differences span C^A. The only missing border directions are V modulo Delta_beta (dimension B'-A+1). Choose i,p and generic alpha satisfying the skew rank conditions and the initial U span condition (both nonempty opens). Let bvec=beta_i-beta_p, chosen with every component nonzero. The cycle derivatives span diag(bvec) S(1^perp), a hyperplane in C^B'. If B' is odd, bvec is outside that hyperplane by the preceding lemma. If B' is even, a third row of beta exists because A>=3; choose its difference from beta_p outside that hyperplane. This is possible since beta row coordinates are free. Complete the beta differences generically to dimension A-1, also preserving distinct entries within columns. Consequently the cycle derivative image plus Delta_beta is ALL C^B'. This supplies all B'-A+1 missing directions. All chosen properties are nonempty Zariski open rank conditions; no requirement to keep the degenerate paired nodes or singular values.

### 2.5 Square case A=B'>=3

There is one missing U direction and one missing V direction. Fix a column v0. Choose a two-row cycle C_x with gamma=e_j-e_k for distinct j,k outside column v0 (possible because B'>=3). An x-perturbation on row i as above gives a V derivative not in Delta_beta for a nonempty open set of alpha,beta. To prove nonemptiness, S gamma is generically not a constant vector: choose v_j=v_k=0 and v_l=1 for an index l different from j,k; at j,k its entries are zero while at l the difference of the two reciprocal u differences is nonzero. These special equalities of v_j and v_k can be removed by generic choice, because the nonconstant condition is open and nonempty. With bvec componentwise nonzero, diag(bvec)S gamma is not a multiple of bvec. Choose the beta row differences to span an (A-1)-dimensional hyperplane containing bvec but not that vector. Thus the projected V derivative of C_x is nonzero. Simultaneously, use the transpose construction for y-perturbation in column v0 into any other column. The transposed argument gives a nonzero U derivative for some two-column cycle (choose two rows and the other column of that cycle distinct from v0). This too is a nonempty open condition on alpha,beta. The two conditions can be imposed together by nonzero polynomial products. For C_x the y-perturbation contributes zero because it has no coefficient in column v0; and x-perturbations contribute no U to cycles, y-perturbations no V. Hence the combined projected derivative on the cycle space has both independent quotient directions. This gives rank 2 in the missing space.

### 2.6 Lifting and symmetry

If a rational matrix N(eps) has initial rank d0 and its projected first derivative from ker N(0) to coker N(0) has rank d-d0, then rank N(eps)>=d over C(eps): choose pivot rows and columns and eliminate the invertible block over C[[eps]], whose remaining block starts with eps times the projected derivative. This elementary argument applies to normalized actual line representatives in the border chart. The constructions above therefore give actual pairs at some nonzero rational epsilon with rank d. Rank is open on the locus where the N_i are lines. Since r=A B'>=d for A,B'>=3, at least one d-label subset is independent in this witness. Relabeling gives a witness for each d-subset, and the product of their nonzero minors proves simultaneous independence for generic x_i,y_i. The structured perturbation witness itself is NOT asserted to give all subsets independent. This proves the q=1 theorem without any finite search or earlier marked-tangent assumption.

### 2.7 Global rank consequence

For q=1 and generic pairs as above, for any h>=0, generic Phi_G has rank min(r,hd). If h>0, choose min(r,hd) labels, divide into groups of at most d labels, and set their G columns to distinct coordinate directions for each group (at most h groups). Their line independence proves the rank lower bound, which equals the dimension upper bound. For h=0 trivial. Generic G may be required to have full row rank when h<=r (intersect the open conditions). By the exact Gale equivalence, for every integer 1<=c<=r,

    f_{a,b,c}(r)=min(abc,r(a+b+c-2)),  r=(a-1)(b-1), a,b>=4.

In particular, for c<=r-ceil(r/(a+b-1)) the r-term tangent is full. Within the expected rank r band this proves the equality, without a divisibility condition. There may be overlap with earlier boundary-band results (F013/F023 and prior literature); this is not an asserted new list of solved formats relative to all existing work. The line-arrangement theorem, rather than just its rank-band consequence, is the main result here.

## 3. Full span of N_i for ALL 3<=r<=B and a,b>=4

A general linear gluing fact: let E_1,E_2,E_3 span V_0 and let L:V_0->C^t be linear. If L restricted to E_1 intersect E_j is onto for j=2,3, then sum_i(E_i intersect ker L)=V_0 intersect ker L. Indeed decompose a vector in ker L as u_1+u_2+u_3; subtract from u_j a vector of E_1 intersect E_j with the same L value and add it to u_1. The corrected u_2,u_3 have zero L value and therefore so does corrected u_1. The same proof works for a connected graph of spaces with onto restrictions on edge intersections, by using a spanning tree.

Set T=(a-2)(b-2)+2 and d_1=a+b-1. There are two exhaustive ranges.

* If r<=T, ANY three generic N_i span V. To prove it for a fixed triple, specialize its three pairs to (e_j,f_j), j=1,2,3, which is possible at generic independent first and second vectors. V_0 consists of bilinear forms with those three diagonal entries zero. Let E_j annihilate row j and column j as well. The three E_j span V_0 because every allowed coordinate cell avoids at least one of the three row-column labels. Each pairwise intersection has dimension (a-2)(b-2)-1 (the third diagonal cell is removed). Let t=r-3. The other t rank-one scalar evaluations are generically onto on both E_1 intersect E_2 and E_1 intersect E_3 since t<=that dimension and rank-one evaluations span the dual of each fixed space. Choose both conditions simultaneously by maximal minors. The gluing fact gives the span assertion after the remaining evaluations. The individual E_j intersections with ker L have generic dimension q, so this is an actual rank-open statement, not enlarged special spaces. Permutation symmetry gives it for every triple simultaneously.

* If r>=d_1, ANY d_1 of the generic N_i span V. Extend the pairs to r_1=B generic pairs, so V_1 subset V of codimension B-r=q-1. For every remaining label i, N_i intersect V_1 is the line from section 2. Any d_1 of these lines span V_1, and N_i maps onto V/V_1 because its dimension is q and this intersection has dimension 1. The sum over any d_1 labels therefore spans V. This is an open condition witnessed by restricting the extended generic configuration. All subsets hold generically.

The ranges cover every r>=3 up to B because T>=d_1-1, equivalent to (a-3)(b-3)>=1. Hence the uniform full-span theorem holds for every a,b>=4 and every 3<=r<=B, regardless of q, not just the q=1 band. In particular one may take k=3 when r<=T, and k=d_1 otherwise, so that every k of the generic N_i span V.

## 4. All-format consequences and precise remaining gap

In the tall case hd>=rq, assume a nonzero generic kernel of Phi. Simultaneous genericity and permutation symmetry imply every projection pi_i(ker Phi) has the same dimension ell: it is dim ker Phi minus dim kernel of the block-deleted matrix. Thus ell>=1. By section 1, W is proper; if ell=q, W contains ALL N_i, contradicting section 3. Therefore

    1 <= ell <= q-1,   pi_i(ker Phi) is proper in every N_i.

This is valid for every a,b>=4,3<=r<=B,h>=1 with hd>=rq, in particular at every ordered critical expected rank in this range (the boundary r=B+1 has q=0 and its N_i are zero). It does not require the two-axis/marked-splitting schemes. The q=1 case is impossible, another proof of superabundant q=1 nondefectivity. For q>=2 it is a restriction, not yet a contradiction.

More quantitatively let delta=dim ker Phi, sigma=hd-rq>=0, and k the spanning-group size from section 3. The left kernel has dimension sigma+delta and is contained in (W^perp)^h. The quotient V/W is spanned by the images of any k N_i, each image of dimension at most q-ell. Hence

    delta <= r ell,
    sigma+delta <= h codim W <= h k(q-ell).

Thus any actual generic defect must satisfy both inequalities for an integer ell in [1,q-1]. They couple the global kernel and cokernel sizes. We have not proved they exclude all remaining triples. They do not, for example, force a contradiction for all perfect formats with sigma=0 and q>=2.

Additional subabundant consequence: whenever 1<=h<=floor(r/k), divide r labels into h groups of at least k and specialize G to the group coordinate vectors. Every group spans V, so Phi is onto V^h, giving the maximal expected tangent rank f(r)=r(a+b+c-2) at c=r-h. In particular h=1, c=r-1 works for all a,b>=4,3<=r<=B. These are general exact rank statements, not a claim that the expected generic rank of every format is now attained. If h=0 the Gale map is zero and the same rank formula is immediate. The remaining goal is full generic Phi rank in all tall/square cases q>=2, specifically to exclude the proper-projection pattern, or a different general mechanism.

## 5. Actual exact regression evidence

Executed Python 3 with NumPy 2.3.5, using only exact integer arithmetic modulo primes 1009 and 1013. Commands `python verify_F044.py` and `python verify_span_and_rigidity.py` in this directory.

* 18 line-span tests: nine (a,b) formats in both fields, including 4x4,4x5,4x6,4x8,5x5,5x7,6x6,6x8,7x7. In all tests normalized line formulas satisfy every actual evaluation and annihilation equation, actual differentiated equations agree with the skew formula for all tested two-row cycle basis vectors, projected first derivative supplies every missing border direction, and at eps=1 the actual normalized or unnormalized N_i span dimension d. All first accepted coefficient attempts. Greedy grouping of the SPECIALIZED line arrangement is not always full (e.g. 4x8 16/21), intentionally logged, and is not used in the proof of uniform generic subsets; that proof uses permutation/open-set symmetry.
* 8 actual original full Jacobian checks: four formats 4x4x7,4x5x10,5x5x14,5x6x18, both fields, exact full row ranks 112,200,350,540 respectively. These use independent generic seeded factors, not the structured grid witness. The finite full ranks are genuine characteristic-zero witnesses by integer minor lifting, while finite rank failures are not characteristic-zero upper-bound proofs.
* 50 generic sum checks: 25 (a,b,r) choices spanning both cases of section 3 in both fields, each with two specified groups verified to span the common actual V (100 group checks). No finite extrapolation is used in the general proof.
* 4 actual defective Gale samples: known exceptions 3x3x3 at r4, 3x5x5 at r7, both fields. All left/right component pairings zero, with W dimensions 3/5 and 3/8, respectively. These are samples outside the a,b>=4 theorem; the general differential identity is proved in section 1.

No local Lean/lake executable, no kernel/axiom audit, no change to official submission PR. Prior F043 ledger append had failed with HTTP429; reconcile it independently rather than claiming prior synchronization. Original conjecture unresolved. Literature: S. Friedland, On the generic and typical ranks of 3-tensors, LAA 436 (2012), 478-497, arXiv:0805.3777, Conjecture 5.1; current FormalConjectures.Arxiv.«0805.3777».TensorRank.isGenericRank_of_le_critical. For context on the distinction between generic and maximal rank, J. Buczyński and M. Michałek, The asymptotics of maximal rank of three-way tensors, arXiv:2611.34052 (2026-11-25), concerns asymptotic maximal rank; it does not establish the exact Friedland ceiling. No literature-priority claim.
