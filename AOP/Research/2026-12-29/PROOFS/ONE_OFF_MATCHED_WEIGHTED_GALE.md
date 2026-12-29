# Weighted Gale exactness one unit above a matched normal budget

AOP three-factor research, 29 December 2026. Paper proof (pending independent audit and Lean formalization). This is an explicit nonmatched infinite band, not all remaining weighted cases. Use the actual normal spaces and exact Gale reduction from THREE_NORMAL_FLOOR.md, and the symbolic all-k matched basis theorem from ALL_K_MATCHED_NORMAL_BANDS.md. That previous theorem is required for generic directness of every k old normal spaces; no computational finite-base assumptions are required.

## Statement

Choose integers k>=3 and q>=2 and old dimensions d,b>=k with
d+b-2=(k-1)q. Assume
q<=d-1, 2q<=b-1, q<=k+1,
and r0=db-kq >= kq+1.
Set a=d+1 and r=r0+b-1=ab-kq-1. In the new format D=ab-r=kq+1, L=a+b-2=(k-1)q+1, and q=D-L, as usual. Then for every c>=1 the affine tangent sum at r general simple tensors of format (a,b,c) has dimension min(abc,r(a+b+c-2)). In particular this gives the true floor witnesses for any such format where r=floor(abc/(a+b+c-2)), including (a,b,c;r)=(5,7,17;22). The conclusion also holds after transposing the two axes used in the construction.

The integer assumptions have infinite scope. For example, k>=4, 3<=q<=k+1, d=k when q<=k-1 and b=(k-1)q-k+2 give d+b-2=(k-1)q; use just the parameter tuples that satisfy the inequalities. At k=4,q=3,d=4,b=7, the old r0=16>=13 and the new r=22. Then c=17, h=5, and abc-r(a+b+c-2)=595-594=1. This is genuinely a non-perfect floor and is not middle-axis divisible (7 does not divide 22). The theorem concerns tangent dimension at the specified r, not at all ranks unless separately filling/nondefectivity together give that conclusion.

## 1. Exact one-row chart: actual geometric graph normals

Take a general old list of r0 actual pairs (x_i,y_i) on A0 tensor B, dim A0=d. Write V0 and N_i^0 for its normal spaces. By the matched theorem, any k of the N_i^0 are in direct sum and span V0 of dimension kq.

Enlarge A0 by one coordinate e_*. Choose a nonzero linear functional chi on B, a vector f0 with chi(f0)=1, and a basis w_1,...,w_{b-1} of ker chi. Introduce b-1 additional actual rank-one marks (e_* - v_l, w_l), with v_l in A0. Keep every old mark unchanged. The new conormal V has coordinates (F,H) with F in V0 and H=F'(e_*,f0) arbitrary, because the new equations prescribe
F'(e_*,w_l)=F(v_l,w_l).
Thus the new scalar rank is exactly r0+b-1 (old marks are independent; the b-1 new equations have independent w_l evaluations along the new row). If chi(y_i)≠0, the true normal of old mark i in this new format is the graph of
P_i(F) = -[sum_l lambda_l(y_i) F(v_l,w_l)]/chi(y_i),  F in N_i^0,
where y_i=chi(y_i) f0 + sum_l lambda_l(y_i) w_l. Indeed the old row and column conditions are precisely N_i^0, and the only added requirement is F'(e_*,y_i)=0. The selected old normals therefore have dimension q at the specialized witness. New marks themselves need no assumed normal dimensions in the local witness; those dimensions are later imposed as generic rank-open conditions on the full actual parameter space.

## 2. Simultaneous actual transfer from one overfull bin to up to q-1 underfilled bins

Let Bbin denote any k+1 distinct labels (not the vector space B), and A_1,...,A_t disjoint sets of k labels each, with all sets disjoint, 1<=t<=q-1. Since r0>=k+1+k(q-1), they can be designated among the old labels. Renaming labels then gives the requisite witness property for any prescribed such subfamilies in the full list of r marks; no actual global bin block must contain only old labels from a single specialized witness.

In the old configuration let Z_B be the kernel of sum from direct sum_{i in Bbin}N_i^0 to V0. It has dimension q; projecting Z_B to any one N_i^0 is an isomorphism because the other k normals span V0 in direct sum. Each A_alpha gives a direct-sum decomposition of V0, so its sum of graph normals in the new format is a graph over V0; denote the graph functional by P_Aalpha.

Choose distinct labels j_1,...,j_{t+1} of Bbin, possible by q<=k+1. Choose vectors u_l in B, l=1,...,t+1, so that the 2(t+1) vectors y_{j_l},u_l are independent and no other old y_i lies in their span. This is possible for generic old pairs and generic auxiliary u_l because 2(t+1)<=2q<=b-1. Require also that the map N_{j_l}^0 -> A0^*, F -> F(-,u_l) is injective, as follows. Its kernel consists of forms descending to A0/<x_{j_l}> and B/<y_{j_l},u_l>; the mark j_l is automatic and r0-1 remaining generic rank-one evaluations have maximal rank. The kernel dimension is
max(0,(d-1)(b-2)-(r0-1))=max(0,q-d+1)=0
by q<=d-1. These assertions are nonempty open jointly on the original list and auxiliary vectors: the stated rank and independence conditions individually have witnesses, using arbitrary quotient simple evaluations where appropriate; the parameter space is a common irreducible affine space, and one takes a product of nonzero minors. All finite nonzero conditions required by the matched theorem may be included.

Choose chi0 vanishing on these 2(t+1) vectors but nonzero on all other old y_i; the annihilator has positive dimension and the excluded conditions are proper hyperplanes. Choose f0 with chi0(f0)=1, and chi1 with chi1(f0)=0 and chi1(y_{j_l})≠0 for every l. Put chi_tau=chi0+tau chi1. In ker chi0 include the independent vectors u_l and y_{j_l}-u_l as part of its basis. Deform each basis vector w(0) to w(tau)=w(0)-chi_tau(w(0)) f0; these remain a basis of ker chi_tau, by direct projection along f0. The residual decompositions of each y_i into this moving basis have coefficients independent of tau, since fixed f0 completes the old basis. In particular y_{j_l} has coefficients 1 on the two vectors of its pair and 0 on all other w coordinates, and chi_tau(y_{j_l})=tau chi1(y_{j_l}).

Only turn on v_l for basis directions corresponding to u_l; all other v in the added marks are zero. For i=j_l, the graph functional on the i-th component of Z_B has a leading simple pole as tau→0. Its leading coefficient p_l is freely selectable as a linear functional on Z_B: projection Z_B→N_{j_l}^0 is an isomorphism and evaluation F→F(-,u_l) is injective, so evaluation on a chosen v_l identifies a surjection A0→Z_B^*. The sign and the nonzero constant chi1(y_{j_l}) can be absorbed in the choice of v_l. Different p_l use different v_l. Choose p_1,...,p_{t+1} independent, possible because dim Z_B=q. All other old graph functionals, in particular the entirety of each P_Aalpha, are bounded at tau=0 because none of those y_i has chi0(y_i)=0.

The new sum-of-normals relation space of Bbin is identified exactly with ker(b_tau) in Z_B, where b_tau(z)=sum_{i in Bbin}P_i(F_i) for z=(F_i). Moreover tau b_tau tends to b0=p_1+...+p_{t+1}≠0. Thus for generic tau≠0 Bbin spans V and has relation dimension q-1. The projection of its relation z to its j_alpha component, then to V/sum A_alpha, is the functional
c_alpha,tau(z)=P_{j_alpha}(F_{j_alpha})-P_Aalpha(F_{j_alpha}).
Here we identify the quotient at an underbin graph with the one-dimensional crossing coordinate. Its multiplied value tau c_alpha,tau tends to p_alpha. Since b0,p_1,...,p_t are independent, the t+1 functions b_tau,c_alpha,tau are independent for generic nonzero tau by a nonzero minor at the limit. Consequently the simultaneous transfer map on the actual relation ker b_tau to the t actual underbin quotients is onto. At t=q-1 it is an isomorphism. This establishes the local transfer with the same actual pairs, not independently sampled normal spaces. Likewise the simple statement that Bbin spans can be extracted from the case t=1.

Validity on a general single list of r actual pairs follows as follows. At the local witness the relevant selected N_i are actual q-dimensional normals; k-groups retain independence, Bbin spans, and the relations and quotients have their prescribed dimensions. Use invertible selected minors of the original evaluation and normal equations to represent all these spaces by rational kernel/quotient bases on one chart. The transfer condition is a nonzero minor there, so defines a nonempty open in the full actual parameter space. For any desired collection of bins and transfer batches simultaneously, take the product of their respective nonzero rank conditions after relabeling, along with the generic full-list scalar and normal dimension conditions. Each local construction is only used to witness one nonempty open, so their explicit specializations need not match numerically. No cross-group independence assumption is made. The existence of any independent k-set and spanning (k+1)-set here can also be obtained in the t=1 witness and propagated to every such subset by the same open-symmetry argument.

## 3. Global weighted rank by the exact projected derivative

Assume c<r, h=r-c. When r<=kh, choose a partition into h nonempty bins of at most k labels (possible h<r). The coordinate weight G0 uses one basis vector per bin and is injective on the direct sum of all normals. When r>=(k+1)h we similarly partition with at least k+1 labels per bin and the map is onto. These achieve the dimension upper bound because D=kq+1 with q>=2.

Else use h bins with e=r-kh of size k+1 and u=h-e of size k. Let G0 be the coordinate-bin weights, of row rank h. The kernel of Phi_G0 is the direct sum of e relation spaces, dimension q-1 each; the cokernel is the direct sum of u one-dimensional quotient spaces. Its expected dimension surplus satisfies
rq-hD=e q-h=e(q-1)-u.

For the case e(q-1)>=u, distribute the u underbins among the e overbins in batches of at most q-1, some batches empty. For the opposite case choose q-1 distinct underbins for every overbin; these disjoint batches exist by the count. For each assigned underbin alpha, let row alpha of Delta G have its sole nonzero coefficient 1 on the chosen label j_alpha from its corresponding overbin's local transfer. All other coefficients vanish. On ker(Phi_G0) projected to coker(Phi_G0) the derivative in Delta G is precisely the direct sum of local simultaneous transfers. Thus it is onto in the first case, injective in the second. All needed local nonzero conditions coexist by the common actual pair argument in Section 2.

For clarity, the rank-lift criterion is elementary: choose a maximal pivot block of size rank(Phi_G0) and complementary bases for its kernel/cokernel. Block elimination on Phi_(G0+epsilon Delta G) gives a Schur block with leading term epsilon times exactly the projected derivative. A nonzero minor of the derivative gives a nonzero leading coefficient of the corresponding Schur minor of size min(dim ker,dim coker), hence the full weighted map attains maximum possible rank for generic epsilon. G retains row rank h on an open containing epsilon=0, so these are true third-factor weights, not independent substitute normal matrices.

The exact Gale formula yields the claimed affine tangent rank; c>=r handled by taking independent z_i. This finishes the explicit one-off weighted band.

## Limits

This does not prove arbitrary normal budgets D or arbitrary q, and does not determine all secant dimensions or prove AOP. In particular the bounds q<=d-1, 2q<=b-1, q<=k+1 and r0>=kq+1 are genuine conditions of our local batch construction, not removable on the basis of the rank counts alone. The t=1 case and undersubscribed transfer remain valid under the respective weaker local conditions, but no broader compulsory floor guarantee is claimed here. No numerical rank evidence or unverified H3 assertion is an input.

## Independent audit clarification (23:59 JST)
When pure coordinate-bin construction gives a singleton group, a specialized relation matrix can contain a coordinate vector in its row span. The rank certification uses only the abstract weighted normal map. Its achieved maximal-rank minor defines a nonempty open in the full shared relation-matrix space. Full row rank and exclusion of every coordinate vector e_i from that row span are also nonempty open conditions (h<r), so intersect these opens to obtain actual nonzero last-factor marks and the same rank bound. No tangent evaluated at zero is consumed. Literature lane independently audited q-graph, pole basis, generic opens, row transfers and Schur rank and passed; example (5,7,17;r22) exact ceiling slack1 computed. No Lean check.
