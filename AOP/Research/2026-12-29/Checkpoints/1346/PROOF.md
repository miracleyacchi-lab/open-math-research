# Actual reciprocal-fraction mixed block q+1/L (one donor, L−1 receivers)
2027-01-02 JST. New local perfect augmented rank theorem for r/s=q+1/L, q>=1, 2<=L<=q+1. Uses ordinary intrinsic owner subkernels, actual physical Cauchy derivative lists, and literal last-vector movement. No arbitrary p/L or universal AOP claim. Peer pending.

Let s=a+1=L d, d>=1, m=qL+1, r=m d<=b. Select m physical source labels, all ordinary in this local sparse chart (m<=b), target extra plane deletes other b-r coordinates. Partition selected labels into G size g=q+1 and receiver label groups H_j size q, j=1..L−1. Initially their actual last projections are distinct axis Y_G,Y_j. Prescribe one actual last-vector move per G owner i:
 Y_G -> Y_G+tau sum_j omega_{ij} Y_j.
H_j fixed. All augmented columns belonging to owner i share exactly its y_i. Need actual full augmented rank m s=L r.

Retained physical rows split into d blocks each m rows, one special block of all m selected ordinary labels, and d−1 nonowner blocks. In each nonowner block use L families of extra-vector supports: h_k (k=1..L−1) on q distinct rows D_k; one f on g rows F; all mutually disjoint. Each h_k leaks weakly into a selected F row. Special block uses L−1 remaining families, h_k supported common G rows with arbitrary nonzero weights u_{k,i} and own H_k rows weights1. Total family count L(d−1)+(L−1)=a, actual v_h independent (disjoint blocks, disjoint D/H supports). All radial columns e_i in special block. At tau0, each nonowner or special G block has kernel L−1, each H_j block coker1; prove simultaneous derivative transfer is invertible.

## Nonowner packet: full rank of leakage forms
Write C(x,y)=1/(x−y). For rows x and pole y use C_beta=C+beta/y. Actual sparse chart derivative after nonzero scaling by (1−epsilon)lambda_i t_i at owner i and nonowner row rate0 yields C_gamma, gamma=−kappa(lambda_i−mu_family)/lambda_i, kappa=epsilon/(1−epsilon).

For nonowner packet witness take lambda_G=1 and lambda_{H_j}=kappa L_j with fixed nonzero L_j, row rate0, all mu_h=0, mu_f fixed nonzero. Formal kappa→0 gives h matrices pure Cauchy on G/H_j, f pure Cauchy on G, f C_beta on H_j with beta=mu_f/L_j !=0. Allowed column scalings nonzero for finite epsilon; limit proves actual rank minors nonzero. For each receiver separately, pole sets G,H_j and row sets D_k,F distinct nonzero.

At zero leakage:
 h_k matrix D_k×G has kernel1, D_k×H_j square full; f F×G square full, f F×H_j independent coker1. Thus G has L−1 independent core-augmented relation lines, H_j coker1. Leak h_k into F row l by scalar eta_k. Source relation compensates via f inverse; target h_k image graph changes and must be eliminated exactly. For a single h family and given H_j, previous one-unit formula applies (same literal leakage and owner-motion calculation):
 A_{i,l}=c_i E_{l,i} ell_l−z_l (C(F,G)^{-1})_{i,l}w_i,
 c_i right kernel C(D,G), z=C(F,G)c, ell left kernel C_beta(F,H), w=ell^T C(F,G),
 E=C(F,G)−C(F,H)C(D,H)^{-1}C(D,G).
Normalize c_i=P_D(x_i)/P_G'(x_i), with P_X(z)=product_{x in X}(z−x); normalize ell by sum ell=1 (if sum0, pure Cauchy left kernel also has sum0, impossible by residue partial fractions).
Exact rational Cauchy identities:
 z_l=P_D(f_l)/P_G(f_l),
 E_{l,i}=P_H(x_i)P_D(f_l)/(P_D(x_i)P_H(f_l)(f_l−x_i)),
 C(F,G)^{-1}_{i,l}=P_F(x_i)P_G(f_l)/((x_i−f_l)P_G'(x_i)P_F'(f_l)).
Let Q(z)=sum_l ell_l/(f_l−z); Q(y)=-beta/y for y in H. Since Q(z)+beta/z has denominator zP_F(z), zeros H, and leading (beta−1)/z, its numerator is P_H(z)((beta−1)z+B), B=beta P_F(0)/P_H(0). Hence
 ell_l=−P_H(f_l)((beta−1)f_l+B)/(f_l P_F'(f_l)),
 w_i=−beta/x_i+P_H(x_i)((beta−1)x_i+B)/(x_iP_F(x_i)).
Substitution yields exact simplified formula
 A_{i,l}= P_D(f_l)/(P_G'(x_i)P_F'(f_l)x_i) *
       [ P_H(x_i) B/f_l − beta P_F(x_i)/(f_l−x_i) ].
The bracket is invertible square Cauchy matrix times nonzero diagonal plus rank-one matrix, hence rank>=g−1=q. Column sums of A vanish (moving all G owners together sends the true relation to zero), or verify from formula; rank=q. Dependence on D only nonzero column scales P_D(f_l). Thus choose L−1 distinct leakage rows l_k in F whose A columns independent (L−1<=q). This choice can be common for all H_j: use same H pole set and beta for all receivers in formal witness, then perturb pole sets distinct (and L_j if desired); all required minors continuous and nonzero near that limit. D_k distinct disjoint physical rows cause only nonzero rescaling. For each actual receiver H_j, independent transfer forms in omega_{ij} imply the row of transfer coefficients on L−1 G relation lines can be chosen arbitrarily; independent rates omega_{ij} across target axes allow choose transfer invertible. Leakages eta_k can take same small nonzero parameter: h_k D supports disjoint, source compensation f linear per kernel, target image graph elimination as previous local formula, so the leading map in leakage is exactly above and no other h-family affects that column's first-order coefficient. Thus finite small leakage and finite nonzero epsilon give actual packet nonempty rank-open. All families share same owner rates and each G owner same actual multi-axis last movement. This is a genuine packet, not separately assigned quotient vectors.

## Special radial packet: all true owner radial columns
Use special h_k support all G rows weights u_{k,i} and H_k rows weights1. G radial pivots leave each h_k supported H_k rows, q×g matrix A_k full row rank, independent kernels c_k (all coordinates generically nonzero). Radial compensation in G rows depends on same family u_k, as below. Each H_j group supplies own radial pivots, and for every k≠j its h_k derivative q columns pivot H_k rows D_jk (q×q invertible); these may also have entries on G rows. Remaining h_j derivative block on G rows has q independent columns diag(u_j) B_j, so actual coker1. Thus no missing radial or row pivots.

For special packet witness choose lambda_G=1, lambda_{H_j}=L_j distinct nonzero !=1, and all special mu_h=0. After dividing derivative column by (1−epsilon)lambda_i t_i and eliminating its own radial entry, row coefficient for target physical row l !=i is
 F_i(l)=(1−lambda_l/lambda_i)/(t_l−t_i)−kappa/t_i.
On G within itself offdiag F_i=-gamma_i, gamma_i=kappa/x_i. Define A_k on H_k rows from G owners, B_j on G rows from H_j owners, D_jk on H_k rows from H_j owners (k≠j), all before v weights. At kappa=0 they are nonzero group-constant times Cauchy, full ranks as stated. All required generic ranks, c_k full coordinates, and B_j left null tildeell_j full coordinates persist. Actual H_j coker after other H_k pivots is represented on G rows by ell_j=diag(u_j)^{-1}tildeell_j.

True G relation for h_k has c_k derivative coefficients and own radial d_{ki}=u_{k,i} sum_{l!=i} gamma_l c_{kl}. Move literal G owner i toward H_j. Before H_j quotient its G-row vector is
 diag(u_k)[ e_i sum_l gamma_l c_{kl} − gamma_i c_{ki} 1 ].
Its H_k-row vector is c_{ki} A_k[:,i]. If k=j these H_k rows removed by H_j radials. If k≠j, eliminating via target h_k D_jk subtracts G-row vector diag(u_k) B_j D_jk^{-1} c_{ki} A_k[:,i]. Thus define g×g residual matrix R_jk with ith column bracket
 e_i sum gamma c_k − gamma_i c_{ki}1 − B_j D_jk^{-1} A_k[:,i] c_{ki}
(last term omitted k=j). Actual receiver transfer linear form on omega_{ij} is ell_j^T diag(u_k)R_jk. All column-vector sums over source labels vanish since A_k c_k=0 and compensation exact.

For k≠j, at kappa=0 first two terms vanish and remaining R_jk=−B_j D_jk^{-1} A_k diag(c_k) has rank q, since each factor full. Its row span equals q-dimensional sum-zero subspace of K^g; persists generic finite kappa. For k=j the transfer form independent of u_j is tildeell_j^T R_jj, generically nonzero: at L_j→0 with kappa finite, B_j after nonzero scalar rescaling tends pure Cauchy, A_j tends Cauchy−kappa/x_i. Exactly the special half-integer proof gives nonzero, because all-zero forms would imply c_j proportional x_i tildeell_{ji} contradicting A_j(x ell)=−(1+kappa) ones. Hence nonempty open for diagonal form in literal special parameters.

Fix receiver j. Once u_j nonzero, ell_j has all nonzero entries. For k≠j vary u_k freely in nonzero coordinate torus; ell_j^T diag(u_k)R_jk ranges densely in sum-zero row space (rank q). Thus can choose these L−2 forms to extend the nonzero diagonal form into independent L−1 forms, since L−1<=q. This is nonempty open in common actual u weights, row slopes, and group rates. One proof per receiver j; all finite opens intersect. Then independently choose omega_{ij} per receiver to obtain any desired row over L−1 source relation lines, for example identity transfer. This proves actual special packet invertible induced derivative and all radial contributions exact.

## Simultaneous blocks and finite Schur
All d local packet proofs use their own fixed disjoint physical row supports/family labels, common source physical row slopes and split rates lambda_i, extra rates mu_h, and one common actual last-direction array omega_{ij}. The different sparse witness rate choices for special/nonowner packets are only to prove nonempty opens on the same irreducible permitted parameter space; there is no inference that these special choices agree. Each packet's induced derivative nonzero determinant is open after constant-rank pivots (true kernels/cokers and full actual matrices); finitely many all intersect. Entire augmented list at tau0 has G kernel dimension d(L−1) and sum of H_j cokernels same. Derivative block diagonal over the d physical row blocks, each invertible by above; thus actual finite nonzero tau augmented matrix full rank. It uses m owners over L actual last axes, exact row rank r*s ratio q+1/L. Intrinsic relabeling makes this compatible with other separate blocks in global proof. Actual true source last-vector lifts exist whenever global projection rank and target span permit; these local projections span all L axes.

This is genuine reciprocal-fraction local result for every q>=L−1, not proof for arbitrary p/L, nor both global critical families yet. No Lean/numerical tensor rank.
