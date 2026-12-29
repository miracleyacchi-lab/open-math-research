# Low-k=2 weighted bands from literal double stars in dimensions four and five

AOP three-factor research note, 30 December 2026 JST. Self-contained paper argument for the stated weight ranges; independent audit and Lean formalization pending. No complete AOP claim or change to H3. The two-normal cross slots are genuine common-pair normal quotients, not free linear data. For related prior work see [F049 §2–5](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Research/undated/f049-global-research/THEOREM.md), blob 05f326eb5d73e52e61a0ef510fa99ac352d9edfa, and [Cross-carry theorem](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Research/2026-12-04/automated-backfill/cross-carry/PROOF.md), blob fb399eb9e6f774fbf300c1883d74c093b3df1b3b. Those prior arguments correctly distinguish literal cross slots from other quotient directions; F049's exact three-normal theorem precedes our independent proof of it.

## Notation and theorem

Let dim A=d>=3, dim B=3+m with m=1 or 2, and choose rank r=d+m(d-1). Write q=d-1, s=m+2, D=ab-r=2q+s, and L=a+b-2=q+s. For a general actual list of r pairs, S is their span in A tensor B, V=S^perp, N_i={F∈V:F(x_i,-)=F(-,y_i)=0}; the generic dimensions are D and q. Then any two distinct N_i have direct sum. Moreover, for every one carry mark t and any ℓ disjoint double groups {i_beta,j_beta} away from t, the map

N_t -> direct sum_beta V/(N_{i_beta}+N_{j_beta})

has generic rank min(q,ℓ s). This is a simultaneous projected rank statement for every prescribed star. If h=r-c for a third dimension c<r, the affine tangent rank at r marks is exactly min(abc,r(c+L)) whenever one of the following holds:

- r<=2h;
- r>2h, e=r-2h, and h<=e floor(q/s);
- r>2h, e=r-2h, and h>=e ceil(q/s).

For c>=r the exact rank holds without these conditions as usual. Hence if s divides q, the exact rank holds for every c. Transposition of the two initial axes is allowed. Mixed parameters not satisfying one of the displayed capacity inequalities remain open in this argument.

## 1. Old row-coordinate model and its actual cross slots

Start with B0 of dimension 3 and d marks (e_i,y_i), where e_i are the A-coordinate basis and every three y_i are independent. The old scalar mark conditions say that every row F_l=F(e_l,-) of the old V0 kills y_l; their d equations are independent. The old N_i is zero in row i; every other row l independently ranges over the line ell_li annihilating span(y_l,y_i). Any two N_i,N_j are disjoint: in a row l outside {i,j} their lines are distinct because y_l,y_i,y_j are independent; rows i and j present only one of the two subspaces. Their old quotient has dimension 2 and reads the missing row direction in row i (complement of ell_ij in y_i^perp) and the one in row j (complement of ell_ji in y_j^perp). These are actual cross slots, equivalently evaluations F(e_i,y_j) and F(e_j,y_i); nonzero on the respective quotients.

For a carry N_t and a fixed disjoint list of ℓ double groups all among old labels, with 2ℓ<=q, each old cross slot on the carry reads precisely the independent one-dimensional row variable at its endpoint; it is nonzero by three-vector independence. The combined old cross map thus has rank 2ℓ. Let K be its kernel, so F has zero rows at every double center and row t. On K, for each pair beta there is a unique decomposition F=F_i^beta+F_j^beta with F_i^beta∈N_i, F_j^beta∈N_j. At a row l outside all double centers and t, F_l ranges in ell_lt, and its first component in ell_li is a nonzero scalar multiple of that row variable, because ell_lt is neither ell_li nor ell_lj. Thus evaluating this component at a prescribed B0 factor gives an actual rank-one scalar test on that independent row variable.

## 2. Literal new marks and their normal graphs

Enlarge B0 to B=B0 direct sum span(f^*_1,...,f^*_m). Keep all old marks. Choose chi on A, x0 with chi(x0)=1, and basis w_1,...,w_(d-1) for ker chi. Add the m(d-1) actual new pairs
(w_l, f^*_p-v_{p,l}) for 1<=p<=m, 1<=l<=d-1 and v_{p,l} in B0.
The new scalar conormal is exactly V=V0⊕C^m, with H_p=F'(x0,f^*_p) free, because the new equations independently prescribe F'(w_l,f^*_p)=F(w_l,v_{p,l}). Thus exactly r new+old scalar constraints are independent. For an old label i with chi(e_i)≠0, the new true N_i is the graph, over old N_i, of
P_i(F)_p = - sum_l lambda_l(e_i) F(w_l,v_{p,l}) / chi(e_i),
where e_i=chi(e_i)x0+sum_l lambda_l(e_i)w_l. This follows from the original conditions F(e_i,-)=F(-,y_i)=0 on old F and F'(e_i,f^*_p)=0. Thus each selected old normal has dimension q, without assuming any special configuration has generic dimensions at new labels. Any two selected graphs remain disjoint. Their full quotient maps onto the old two cross slots, and on old K the remaining quotient readings for pair beta are exactly
P_t(F)-P_i(F_i^beta)-P_j(F_j^beta).
This is a comparison in the genuinely shared actual V chart: the old decomposition is unique.

## 3. Simultaneous extra quotient slots via assigned helper rows

First treat 2ℓ<=q. Assign to each recipient pair beta up to m distinct helper old row labels, altogether t0=min(mℓ,q-2ℓ) helper labels outside every pair and the carry; make these sets disjoint. For pairs with helpers choose nonzero w_beta equal to a linear combination with nonzero coefficients of its helper e_l. Choose chi0 that kills each such w_beta and each corresponding e_{i_beta}; require chi0(e_t) and chi0(e_{j_beta}) nonzero, and nonzero on every i_beta with no helpers. These conditions coexist because those coordinate vectors lie on disjoint coordinate support from all the prescribed killed subspaces; in particular no quotient slot is silently abandoned. We need not require helper rows themselves to be nonpole. Choose x0 with chi0(x0)=1 and chi1 with chi1(x0)=0, nonzero on every old e_i on which chi0 vanishes. Put chi_tau=chi0+tau chi1. The vectors w_beta and e_{i_beta}-w_beta are independent and may be included in a common basis of ker chi0, by disjoint coordinate supports. Deform each basis vector w to w-chi_tau(w)x0, which gives a basis of ker chi_tau with the residual basis coordinates of old vectors fixed. For each beta turn on the v_{p,l} only on that beta's basis direction e_{i_beta}-w_beta, and take all other v zero.

Every term P_t,P_{j_beta}, and the i of a recipient with no helpers, is bounded at tau=0 by its nonzero chi0. At pole i_beta the leading graph value on F_i^beta is, up to the nonzero scalar chi1(e_i_beta),

H_{beta,p}(F) = F_i^beta(w_beta,v_{beta,p}).

Indeed the first argument e_i_beta-w_beta in the residue loses e_i_beta since F_i^beta∈N_i. Its restriction to K depends only on the designated helper row variables in pair beta by support of w_beta. On each helper row l the factor appearing in F_i^beta is a nonzero scalar times the corresponding covector ell_li. With one helper, choose v_{beta,p} to control its covector evaluation as desired. With two helpers their row covectors ell_li are independent because y_l1,y_l2,y_i are independent; choose corresponding dual test vectors v_{beta,p} so the two desired quotient coordinates read the two rows independently. This is the step m<=2; it is not extended to all third-axis group sizes. Consequently, after multiplying each extra quotient row by tau, the chosen t0 rows have independent leading functionals on K with disjoint helper supports between recipients, and a nonzero minor persists at nonzero tau. Combine with the old 2ℓ independent cross slots to give rank at least 2ℓ+t0=min(q,ℓ s), and equality by dimensions.

For a larger list of ℓ double groups with 2ℓ>q, select only ceil(q/s) pairs (available since s>=3). For q>=2 one has 2 ceil(q/s)<=q; the selected subset therefore fits among the old d marks along with the carry, and the above rank is q. This proves the result for any longer list allowed by the total mark count. In every construction the specific tested carry and needed pairs can be relabeled into the old list. At a witness the tested normals are all genuine q-dimensional graphs and pair quotients true s-dimensional quotients. On a suitable chart their bases are rational via invertible pivot minors. Thus the found nonzero rank is a nonempty open condition in the full actual pair space; impose generic dimensions for the untested normals by intersecting opens. Permuting labels and taking a finite product of nonzero minors makes every selected star valid simultaneously on one common list. It does not claim the literal local specializations for different stars coincide.

## 4. Weighted composition and one nonperfect strict rectangular family

Use the exact H3 Gale rank-nullity bridge (THREE_NORMAL_FLOOR.md). For c<r set h=r-c. If r<=2h, partition labels into h nonempty bins of at most two with coordinate G columns; every such sum is independent, and this makes Phi_G injective. Otherwise put 2h labels in disjoint pure double bins on the h coordinate directions and keep e=r-2h carry labels. The 2h q pure directions are independent. In the quotient by their span, assigning a carry column to several distinct basis directions gives precisely the star in Section 3. Assign disjoint receiver sets to distinct carries. If h<=e floor(q/s), allot every double bin to one carry, with at most floor(q/s) per carry. Its map is onto all assigned quotients, so Phi_G is onto. If h>=e ceil(q/s), give each carry ceil(q/s) disjoint bins; each maps injectively, hence Phi_G is injective. In each case the rank meets the dimension upper bound. G has row rank h from the pure bins; intersect the attained nonzero minor open with e_i outside row span of G for every i (possible h<r) to ensure all actual third factors Z e_i are nonzero. For c>=r take independent third factors. This completes the theorem.

For the genuine strict rectangular family with dimensions (4,d,d+1), take m=1, d>=4, d≡1 or 2 mod 3, and r=2d-1. Then q=d-1, s=3, h=d-2, e=3. The onto criterion h<=3 floor((d-1)/3) holds exactly on these two residue classes. The actual nonzero tangent rank attains the expected floor and
abc-r(a+b+c-2)=4d(d+1)-(2d-1)(2d+3)=3.
Since 3<a+b+c-2, r is the true floor, and d does not divide r. The companion slack-3 lemma will certify filling at r+1 by one additional true point, hence every secant rank has the expected dimension on this family. This is not a claim of priority versus all earlier project results or literature.

## Limits

The two-helper construction explains a particular way to recover real missing quotient slots; it stops at m>2 and does not by itself solve the disjoint-bin capacity gap. For general central low-k formats use the actual multi-source projected R_w of F049, the reusable cross-carry/first-order rank lemmas, and genuine shared-factor star geometry. No transfer with only dimension-count hypotheses is accepted. No new Lean theorem, external submission, or official H3 mutation is claimed.
