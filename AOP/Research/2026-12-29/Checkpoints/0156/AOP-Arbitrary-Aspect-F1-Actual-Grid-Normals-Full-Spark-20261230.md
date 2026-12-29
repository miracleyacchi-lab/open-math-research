# All-width f=1 by actual grid-normal perturbation

30 December 2026 JST. New characteristic-zero paper proof; independent audit requested, not Lean. Let vector dimensions 8≤a≤b and third dimension c≥1. Put m=a−1, n=b−1, L=a+b−2=m+n, E=L+1, r=ab−E=mn. Then the actual r-point affine Segre tangent rank is min(abc,r(L+c)) for every c. In particular all strict balanced formats with true critical floor offset f=E−L=1 are solved without a restriction on b/a. The new grid proof below covers b≤(a−1)²−2(a−1)+2, hence b<5(a−1) for a≥8. For b≥5(a−1) the independently audited high-end physical note supplies the subabundant assertion (and its same physical normals plus Gale formula also give the fixed-rank assertion with the rounding choice below; see scope at the end).

## 1. True quotient normals on an actual rectangular grid

Use A-basis e_0,e_1,…,e_m and B-basis f_0,f_1,…,f_n. Use actual pure marks
  x_ij=e_i+u_ij e_0,   y_ij=f_j+v_ij f_0,      1≤i≤m, 1≤j≤n .
These mn products are independent by their interior (i,j) coordinates. Let S denote their span and Q=(A⊗B)/S, dim E=m+n+1. Coordinates on S^⊥ are F_00, A_k=−F_k0, B_l=−F_0l; all F_kl with k,l≥1 are determined by the actual radial equations
  F_kl=u_kl B_l+v_kl A_k−u_kl v_kl F_00.                          (1)
Choose u values distinct inside each fixed row, and v distinct inside each fixed column. For the normal to the quotient pair tangent K_ij, impose F(-,y_ij)=F(x_ij,-)=0. The e_0 and f_0 evaluations give B_j=v_ij F_00 and A_i=u_ij F_00. The other A-arm equations become (v_kj−v_ij)(A_k−u_kj F_00)=0 for k≠i; the other B-arm equations become (u_il−u_ij)(B_l−v_il F_00)=0 for l≠j. Thus each normal line is unique, K_ij is a true hyperplane, and its F_00=1 representative is
  n_ij=(1,U_j,V_i),    U_j=(u_kj)_k, V_i=(v_il)_l .                (2)
Every calculation concerns the actual pair tangent after its radial point is removed. Near the grid, projection of S onto interior coordinates remains invertible and F_00,A_k,B_l remain a common quotient chart; the exact same rank minors give the rational normal representatives with F_00=1 on an open set.

At a generic grid these normals have span H_0 with coordinates (base vector) plus the affine difference spans of U and V. If n≥m+1, A-differences have rank m and B-differences rank m−1. The missing dimension is n−m+1 exactly, represented by B-standard coordinates indexed by a fixed set T of that size; the J complement has size m−1 and the B-difference span projects isomorphically to the J coordinates generically. If n=m, the same B assertion holds with |T|=1, and additionally there is one missing A direction, represented by any specified A-standard coordinate once the A-difference span projects isomorphically to its complement. These are nonempty polynomial rank opens (U and V independently generic).

## 2. Exact derivatives under one genuine source move

Fix source (i,t) and a different row p. Perturb x_it only by ε e_p. The radial equation (1) changes only at k=i,l=t, where its right side has the additional term
  −ε [F_pt−v_it A_p].
At a target (i,j) on the same row with j≠t, the A coordinates are unchanged and the only possible normal-coordinate derivative is B_t. Directly insert (1) into F(x_ij,f_t)=0 and differentiate to obtain
  B_t'(i,j) = (v_it−v_pt)(u_pt−u_pj)/(u_it−u_ij).                 (3)
Indeed A_i=u_ij remains, while at ε=0 the extra bracket equals (v_it−v_pt)(u_pt−u_pj). At a target (k,t) on the same column with k≠i, the B coordinates are unchanged and only A_i may vary. Its derivative is
  A_i'(k,t)=−u_pt,                                                (4)
independent of k: in F(e_i,y_kt)=0 the bracket at zero is u_pt(v_kt−v_it), and the coefficient on A_i is v_it−v_kt. At a target in neither row nor column all normal derivatives vanish. The moving source target itself will never be used in the relation derivatives below. Exchanging axes gives all analogous formulas for a y move, with the same sign convention. These formulas follow from rank-one moves, not from freely modifying a quotient conormal.

## 3. Simultaneously recover the missing B dimensions

Assume b≤m²−2m+2, i.e. |T|=b−m≤(m−1)(m−2). Fix one reference row p. Partition the columns t∈T among source rows i≠p into sets T_i of at most |J|−1=m−2 each. For each t∈T_i use the actual x move at (i,t) along e_p; all chosen moves are distinct, with a common parameter ε. Choose one reference column j_*∈J, and for each i choose |T_i| distinct other columns j∈J. The zero relation at ε=0
  R_ij=n_ij−n_i,j_*−n_pj+n_p,j_*
has derivative supported just on B_t with t∈T_i. This follows by (3) and the never-used source columns t∉J: different source rows and the unchanged reference row cannot affect it. It has coefficient at t
  (v_it−v_pt) [ (u_pt−u_pj)/(u_it−u_ij)
               −(u_pt−u_p,j_*)/(u_it−u_i,j_*) ] .                 (5)

These block matrices are generically invertible. To see a nonzero determinant as a rational function, specialize u_pt=1 on T and u_pj=0 on J, and take distinct u_it=α_t, u_ij=β_j in each changing source row, with α_t avoiding all β_j. Choose v_it−v_pt≠0. The bracket (5) becomes
  1/(α_t−β_j)−1/(α_t−β_*)=(β_j−β_*)/[(α_t−β_j)(α_t−β_*)].
Discarding nonzero row and column factors leaves a square Cauchy matrix. Its determinant is nonzero, for example a relation among the rational functions 1/(α_t−z) with zeros at |T_i| distinct β_j has numerator of degree <|T_i| and hence vanishes identically; taking residues forces zero coefficients. The specialization need not itself satisfy all distinctness conditions in the reference row, since these already derived rational functions have no poles here; the nonzero numerator proves a nonempty open on the actual generic distinctness chart. All block determinants, quotient conditions and original coordinate-span conditions therefore hold together. The R_ij derivatives give a basis of the missing B quotient modulo H_0.

## 4. Equal dimensions: one more direction by a transverse move

If m=n, |T|=1, write T={t}. Use one B-source row i_B and its reference row p. Pick a third row k_A distinct from both and a column q∈J; add the actual y move at (k_A,t) along f_q. The B relation uses columns in J and rows i_B,p, so is untouched by this new move. For an A relation take columns t and j'∈J and two distinct rows k,k' outside {k_A,i_B}; there are two such rows since m≥7. Use the four-term rectangle relation, first on column t then subtract column j'. For the x move at (i_B,t), both column-t target derivatives equal −u_pt in the same A_iB coordinate by (4) and cancel; both other targets are unaffected. For the y move the two column-t derivatives are only in A_kA and the other targets are unaffected. The symmetric formula for the derivative at (k,t) is
  (u_kA,t−u_kA,q)(v_kA,q−v_kq)/(v_kA,t−v_kt).
Its difference with the formula at k' is nonzero generically: the two numerator entries v_kq,v_k'q are free separate variables, with nonzero leading factor and denominators independent of them. Thus the A relation derivative is a nonzero A_kA representative of the last missing coordinate. By the separate A-projection open from §1 this lies outside H_0 plus the B direction. Both witnesses are polynomial opens on the same literal rank-one family; no independence of arbitrary conormal entries is assumed.

## 5. Full spark, true last factors, and exact r-rank

Fix grid parameters in the common open. Keep a basis from the original normals for H_0. Use each relation vector at ε≠0 divided by ε; these are true linear combinations of the normal representatives in the common quotient chart. At ε=0 their limits are the missing-coordinate basis just proved. The complete E×E minor is nonzero at the limit, hence at some nonzero ε. We have proved that the **span of all true normal lines** has dimension E on a nonempty open in actual AB mark space. This parameter space is irreducible. Some E-subset is independent at the witness; by permuting the actual marks, every fixed E-subset admits a nonempty independence open. All these opens intersect, yielding full spark on a single literal mark tuple. Every needed smaller subset is then independent as well. This is stronger than a generic count of dimensions.

For c<r choose actual third vectors z_i spanning C, with g=r−c generic relations, columns g_i in a full-row-rank Gale matrix. The conormal after the actual radial S⊗C piece consists of maps F:C→Q^* with F(z_i)=λ_i n_i. Such a tuple in (λ_i) comes from F exactly if Σ_i λ_i n_i⊗g_i=0. The matrix with columns n_i⊗g_i has generic rank min(r,Eg): split a set of that many columns into g groups of at most E, assigning a common coordinate vector of the relation axis to each group; full spark gives a nonzero minor. The generic full-row-rank open where no standard coordinate vector lies in the row span intersects this rank open; taking an actual linear quotient of the r-dimensional coordinate space by its row span yields nonzero z_i and exactly those relations. Hence true corank max(0,r−Eg)=max(0,cE−rL). For c≥r use linearly independent actual last factors to get rc+rL directly from the actual hyperplanes. Thus the claimed exact fixed-rank result holds on the new grid range.

For b≥5(a−1) the already independently reviewed AOP-Arbitrary-MinAxis-Physical-High-End-f1-20261230.md gives exact independence at and above c_*=ceil(rL/(L+1)), i.e. every true f=1 critical floor. Its same actual individual omissions and last-direction formula also give the ceiling side at the fixed rank if the omissions are assigned the version below: for c<c_* write g=r−c, then g≥floor(r/(L+1))+1; the archived demand e_h=(m_h+1) floor(r/(L+1))+t_h has t_h≤u+2≤m_h+2. Choose the balanced t_h with the extra one(s) only on larger chains if necessary, to ensure t_h≤m_h+1; this is possible since sum capacities Σ(m_h+1)=L+1 and s≤L. In either case the Hall bound e_h≤(u+2)(a−1) from the original proof remains valid. Then the old untruncated defects e_h−(m_h+1)g are all ≤0. If one uses only the archived independence statement without this extra allocation, the present all-a critical-floor assertion needs nothing on the ceiling side.

The new content is the true explicit grid-normal derivative/full-spark witness at small aspect, not a general f>1 theorem nor a formal proof. For a≥8 the new grid range covers b<5(a−1), since (m−1)(m−2)≥4m−1 for all m≥7, so the two routes overlap or meet without a gap.
