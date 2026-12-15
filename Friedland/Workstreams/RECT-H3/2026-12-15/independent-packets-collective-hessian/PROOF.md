# Independent tangent packets and Hessian defect bound (RECT-H3)

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3, all 4<=a<=b<c<(a-1)(b-1), r=ceil(abc/(a+b+c-2)), integer grid D=2abc+1.

Status: mathematical sufficient criterion for general a,b,c; not unrestricted H3. No H2 or unverified earlier theorem used. Historical baseline 2ee64da9684de14f7043fdf328cfa04c968df58c (moving-contact-hessian). Main was 37 commits ahead at comparison; PROOF_TRACE.md blob ee997b3041e622da1254676070627660f413ce0e. The parallel arbitrary-leading-negative-bands proof inspired ordinary cross routing; no novelty claim over the full archive. Related literature: Friedland arXiv:0805.3777; Abo--Ottaviani--Peterson arXiv:math/0607191. Official H3.R1.H1 proved, H3.R1.H2 open at inspection, reduction PR 186426 merged as reported by Left to Solve. No Lean or official submission.

## 1. Definitions and theorem

Let L=a+b-2, E=ab-r, h=r-c, S=rL-cE>=0. Write E=gL+Y, 0<=Y<L, K=r-gc. Then S=KL-cY. Strict H3 gives E>=L (at c=(a-1)(b-1)=ab-L-1 the continuous expected rank is at most ab-L; monotonicity gives r<=ab-L), and E/L<=ab/(L+c)<a/2 since c>=b+1. Thus 1<=g, 2g<a, and K>=0. All integers below.

Define an extra group count s as follows:
* If Y<L-g(g+1), set s=0.
* Otherwise if g=1, q=min(floor(Y/2),floor((a-1)/2)*floor((b-1)/2)), and s=min(K,floor(cq/(q+1))).
* Otherwise g>=2, q=min(floor(Y/(g(g+1))),floor((b-2g)/(g+1))). Set s1=min(c-2,floor(cq/(q+1))), s2=floor(c/2) if Y>=L-2g and 0 otherwise, s=min(K,max(s1,s2)).
Put m=gc+s.

Theorem A: for general r pairs (x_i,y_i) and general z_i in C^c, any specified m of the first-second tangent pieces, in the quotient by all r radial tensors tensored with C^c, form a direct sum of m subspaces of dimension L. In particular mL<=cE.

Theorem B: Let nu=abc-rank of the full tangent map, and let k0 be the least integer 1<=k<=a-1 with k(L-k)>=r, if one exists. If there is no k0, H3 holds. If nu>0 then
    1<=nu<= (K-s)(L-k0)-S
            = cY-sL-(K-s)k0.
Hence H3 holds if the right side is <=0. If K=s the direct-sum theorem itself proves H3. All assertions are for arbitrary allowed integers, not asymptotics or a finite computation.

Theorem C (collective version): take the entire annihilator N of dimension nu and at a marked point the local Hessian blocks H0(T), J(T) on V=(X/<x_i>)+(Y/<y_i>) and Z'=Z/<z_i>. Let K0=intersection_T ker H0(T), W=intersection_T ker J(T)^t, ell=L-dim W, rho=dim K0-dim(K0 intersect W). Define stacked linear maps H(v)=(H0(T)v)_T and J(w)=(J(T)w)_T using any basis of N. Put j=rank J, sigma=rank of J followed by restriction to K0 in each component, u+v=L-dim K0 (u,v are the collective left/right matrix support dimensions). The projected common Hessian kernel has exact dimension
    dim(W intersect K0) + dim(H(W) intersect im J).
Consequently its dimension is at most min(L-ell,L-u-v-rho+j-sigma). The actual local relation image is inside this space; one can replace L-k0 in Theorem B by the minimum of this bound and L-k0, taking a generic marked point. This genuinely keeps the same third-factor direction for all annihilators. It need not strictly improve B when nu=1.

## 2. General packet lemma (proof of A)

Let X=C^a, Yspace=C^b, V0=X tensor Yspace, p_i=x_i tensor y_i, P=span of all r p_i. Generically dim P=r by coordinate-cell specialization. W0=V0/P has dimension E. The image R_i of A_i=x_i tensor Yspace+X tensor y_i in W0 has dimension L: A_i has dimension L+1 and the other r-1 radial tensors are independent in V0/A_i since E>=L. This independence follows from the spanning of the quotient by rank-one images and the existence of a suitable coordinate configuration. All generic statements used below are finitely many nonempty Zariski opens on the same irreducible raw pair space.

Select m labels divided into c nonempty groups of sizes t_j, with each t_j<=a. Suppose E>=t_j L-t_j(t_j-1) for every group. Assign each group of size >=2 to one different group as its destination, and no assignment is needed for singleton groups. At each recipient of size t, assume:
(i) The incoming groups of sizes u_j can be assigned disjoint u_j by u_j Cartesian blocks of coordinate cells in an (a-t) by (b-t) rectangle (blocks may share first coordinates but not cells).
(ii) sum_j u_j(u_j-1)<=E-tL+t(t-1).
Then the selected m pieces R_i tensor z_i are independent at general z.

Proof. The sum of the actual (unquotiented) A_i in a group of t independent first and second labels is X_group tensor Yspace+X tensor Y_group, of dimension t(a+b-t). The remaining r-t radials project independently in its quotient when E>=tL-t(t-1). Its image in W0 thus has dimension tL-t(t-1). The direct-sum map from the group's t copies R_i to W0 has kernel of dimension t(t-1). For each ordered pair i!=j in that group, the actual crossed tensor x_i tensor y_j lies in A_i and A_j. Its two opposite copies are a relation, and these t(t-1) relations are independent: in any one R_i all the incident cross vectors are independent modulo its radial (use independent owner axes and P intersect A_i=span p_i). They form a basis of the kernel.

For a recipient, quotient V0 by the sum of its actual A_i; the result is (X/X_group) tensor (Yspace/Y_group). For each incoming group choose its projected factors to be the diagonal labels of its assigned Cartesian block. Its radials and every ordered off-diagonal cross are distinct cells. Assign all the other r-t projected radial labels to remaining distinct cells, avoiding those crosses. This is possible since (ii) is exactly r-t+sum_j u_j(u_j-1)<=(a-t)(b-t). Thus the incoming crosses remain independent modulo P and the recipient's tangent sum. This is an actual shared-factor witness, not an independence assumption about arbitrary abstract spaces. For each recipient the resulting rank condition is a nonempty open; intersect all of them and the group/radial opens. This permits different coordinate witnesses for different recipients without imposing inconsistent common coordinates.

Initially choose all z_i=e_j for group j. The selected map M(0): direct_sum R_i -> W0 tensor C^c has independent slice blocks, with kernel equal to the direct sum of the group cross kernels just described. For source group j with destination d(j), move its z_i to e_j+epsilon lambda_i e_d(j), with distinct lambda_i within the group. A cross relation for ordered pair (i,l) then maps under M'(0) to (lambda_i-lambda_l) times the actual cross in the destination slice, up to sign. By the recipient independence conditions, the induced map ker M(0) -> coker M(0) is injective, including when several source groups share one destination. The usual elementary Schur elimination proves M(epsilon) has full column rank: choose a nonzero rank block of M(0), eliminate, and a maximal minor of the remaining Schur block has nonzero lowest epsilon coefficient from the injective induced derivative. Hence independence holds on a nonempty open. No artificial variables or independently moving shared factors are used.

Apply the lemma first with c groups of size g and a cycle of destinations (no moves if g=1). Each receiver has capacity E-gL+g(g-1)>=g(g-1); the source block fits because 2g<a. Thus m=gc is ALWAYS independent. This includes every leading multiplicity allowed in H3.

For s extra labels, use c-s groups of size g and s of size g+1. The latter's group-rank condition is Y>=L-g(g+1). If g=1, each singleton receives at most q pairs, each in a disjoint 2x2 block of its projected rectangle. Its capacity is Y, so q<=floor(Y/2). The inequality s<=q(c-s) is precisely ensured by the formula. No outgoing singleton cross is needed.

For g>=2 and the s1 option, the c-s>=2 small groups form a cycle, each receiving one small predecessor and at most q big groups, with each big group assigned to one small group. Pack the incoming blocks side by side along the second coordinate of the receiver quotient: a-g>=g+1 and b-g>=g+q(g+1). Capacity is g(g-1)+Y, and incoming count <=g(g-1)+qg(g+1). Big groups receive no crosses and satisfy the group-rank condition. The formula for s1 ensures the required allocation. For the s2 option use a single cycle alternating big groups with small ones, inserting surplus small groups anywhere without consecutive big groups. This is possible since s<=floor(c/2). A big receiver receives a small predecessor, capacity Y-L+g(g+1)>=g(g-1) because Y>=L-2g. A small receiver receiving a big predecessor has capacity Y+g(g-1)>=g(g+1) because L>=4g and Y>=L-2g. Every incoming single block fits since 2g+1<=a<=b. If s=0 revert to the original cycle. Capping s by K preserves the corresponding allocation. This proves A, including K=0 and Y=0.

## 3. Moving contact proof of B

The full Jacobian is the differential of sum_i x_i tensor y_i tensor z_i. Third-factor variations span P tensor C^c, of dimension rc. Quotienting by that entire space leaves the map M: direct_sum_{i=1}^r R_i -> W0 tensor C^c, with rank cE-nu, so dim ker M=rL-cE+nu=S+nu. For a fixed selected subset of m labels the restriction is injective by A. Projection of ker M to the remaining r-m=K-s components is therefore injective. By label symmetry the dimension e of its image at any one label is generically the same. Hence S+nu <= (K-s)e. Even without that symmetry it suffices to bound every local image.

For completeness the Hessian restriction is proved directly. On the nonempty maximum-rank open, every Jacobian kernel vector extends locally as a differentiable (indeed rational after choosing a nonzero rank minor) kernel section. Differentiating Df R=0 and pairing with any T in the annihilator yields T(D^2 f(delta,R))=0 for every delta. Vary delta at one label. On the tangent quotient of its first and second factors let v denote its pair of variations, w its third-factor variation modulo z_i. The local equations are H0(T)v+J(T)w=0 and J(T)^t v=0. Here H0(T) is the symmetric off-diagonal block with matrix F_i=T(-,-,z_i) on X/<x_i>, Yspace/<y_i>. Any M-kernel vector lifts to a full Df-kernel vector by choosing third variations to cancel its residual in P tensor C^c. Changes in the lifts along radial directions do not affect the stated Hessian equations because T kills the marked tangent space. Thus for any two elements v,v' of the local projection, v'^t H0(T)v=0. This projection is totally isotropic for every H0(T). If F_i has rank k then H0(T) has rank 2k, and its maximal isotropic dimension over C is L-k (quotient by the radical and use dimension of the orthogonal complement). For generic defective parameters some T with nonzero F_i exists at every label: if generic evaluation at one label were identically zero on N, symmetry implies it is zero at all labels, and the spanning of Z by the z_i would give N=0.

Any nonzero F_i of rank k must satisfy r<=k(L-k). Indeed, fix its own marked pair and quotient by its two axes. The projective rank<=k variety of (a-1) by (b-1) matrices has dimension k(L-k)-1. Each of the other r-1 independent generic rank-one evaluations cuts every surviving nonempty projective component by at least one in dimension (no nonzero bilinear form vanishes on all rank-one pairs; avoid the finitely many component-wise identically zero choices successively). Thus if r>k(L-k) there is no such F_i. The rank count holds for each i simultaneously. We conclude e<=L-k0, and B follows. This argument does not assume independent null forms, injectivity at all r labels, or the conjecture at any smaller rank.

The integer grid in the official statement follows whenever full Jacobian rank holds over C: choose a nonzero abc-square minor of its polynomial entries. Every entry has total degree two in the raw coordinates, so the determinant has total (and individual) degree <=2abc. A nonzero polynomial with individual degrees <=2abc cannot vanish identically on the Cartesian grid {0,...,2abc} (successive univariate interpolation). The resulting fixed integer points give surjectivity over C for every tensor, with the exact official r and D.

## 4. Collective Hessian proof (C)

For all T simultaneously, the common Hessian equations are exactly v in W and H(v)=-J(w) with ONE common w. Projection to v thus has dimension dim ker(H|W)+dim(H(W) intersect im J). The kernel is W intersect K0, of dimension L-u-v-rho. Every component of H(v) annihilates K0 by symmetry, so the intersection is contained in the kernel of restriction to K0 on im J, of dimension j-sigma. Also the projection is contained in W, proving the stated bound. This may improve single-form bounds; for instance on A+B pair coordinates, take F_j=e_1 tensor f_j for j=1,...,B and J_j=0, with f_j a basis. Each individual nonzero form has rank 1 and bound L-1 (or exact kernel projection L-2 when J=0); common projection is L-(1+B)=A-1. This is a local example, NOT a claimed global H3 obstruction. The dimensions are invariant under choice of annihilator basis.

## 5. Verification and limitations

Integer-only scan, 4<=a<=25, a<=b<=50, all strict c, 295020 formats. Compared solely to earlier elementary one-Hessian inequality h(L-k0)-S, not all prior work:
- g>=2: 118279. Universal equal-size packet alone closes 4169 additional formats, all Y=0.
- Mixed formula applies with s>0 to 22481 formats.
- With Y>0, combined criterion closes 1450 additional formats (g=1:1245; g=2:161; g=3:27; g=4:12; g=5:5), 96 of which already follow from mL=cE, and 1354 use the isotropic inequality beyond the independent square test.
- Rank-k candidate totals under just these elementary bounds: 1019751 -> 997177 -> 990982. The mixed improvement removes at least one k in 1739 formats.
- These are comparisons with a deliberately limited baseline; many may already be covered by parallel constructions or published results. No new-to-literature or archive-wide count asserted.

Example (5,6,7): L=9,r=14,E=16,g=1,Y=7,K=7,S=14,k0=2,s=5,m=12. The selected 108-dimensional quotient subspace is independent in the 112-dimensional quotient target. If nu>0, S+nu<=2(9-2)=14, contradiction. This needs Hessian argument, not just an independent square. Example (7,19,24): L=24,r=67,E=66,g=2,Y=18,K=19,S=24,k0=4,s=18. m=66 and mL=cE=1584, so independent square suffices.

GF(1009) actual shared-factor quotient replay, with all radial labels retained:
(5,6,7) mixed m=12,r=14, selected rank 108/108, full specialized 112/112
(6,6,10) mixed m=r=18, selected rank 180/180
(7,19,24) mixed m=66,r=67, selected rank 1584/1584
(8,8,9) base m=18,r=26, selected rank 252/252, full specialized 342/342
(10,10,11) base m=33,r=38, selected rank 594/594, full specialized 682/682
(13,16,17) mixed m=76,r=81, selected rank 2052/2052 (alternating option).
Local recipient rank and group kernel ranks were also checked in each of the six replays. Finite computations are diagnostic and not used in the proof. Full specialized ranks not measured in other three cases beyond selected ranks. The general collective bound was proved on paper; no separate regression for it. Full arithmetic and replay scripts saved separately. No third-party independent review or Lean. Unrestricted positive-remainder region remains open. No work on H2.

Next: increase the independent subset m by splitting the outgoing crosses of a large source across multiple receivers while respecting shared weights (not assuming they are independent); combine any improved m with the collective Hessian bound, especially for small positive remainders and near-square configurations. Parallel proof trace reports whole E=2L+3,...,+6 and wider gated bands; those were not independently re-proved here. No destructive edits.
