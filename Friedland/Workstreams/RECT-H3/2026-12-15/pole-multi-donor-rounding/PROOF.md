# RECT-H3: pole degeneration for general multi-donor rounding
Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Fixed predecessor bc6af4da2e516ac26f3f4ea107483e565b48d9b0 (missing-grid-polynomial-perturbation). Diff to main at start: six commits, six new Erdős1052 paths, no Friedland changes. Partial paper proof, not all H3. No H2 or official repository changes.

## Theorem
For a,b>=4, a<=b, 2<=p<b, put L=a+b-2, E=L+p, n=ab-E, E=pK+d, 0<d<p, u=ceil(K/(p+1)), v=K-u, M=b-p. Suppose
    K>=3, u<=v<=pu, v>=a-1, M>=(p+1)u+d,                    (1)
    m0=p/gcd(p,d)<=a-2.                                     (2)
Then for EVERY positive integer c the sum of n general affine Segre tangents in a x b x c has dimension min(abc,n*(a+b+c-2)). The d=0 case is the earlier independent-mark donor theorem when its missing-grid criterion holds. In particular a>=p+2, b>=(p+1)(a+2p) works for all residues; (1),(2) allow p>a in some cases. No claim that these cover all H3.

## Local lemma
Let U be the bilinear forms vanishing on n general pairs (x_i,z_i), V_i in U the forms annihilating both x_i tensor C^b and C^a tensor z_i. Their generic dimensions are E,p (independent generic rank-one cuts, also after the two-factor quotient for one mark). Given disjoint K-element sets J_s, s=1,...,m<=min(a-2,p), and q distinct extra receiver marks t_j, 1<=q<=ceil(md/p), put H_s=sum_{i in J_s}V_i. Under (1), dim H_s=pK and the map
    direct_sum_s ann(H_s) -> direct_sum_j V_{t_j}^*,
    (w_s) -> (sum_s C_js w_s|_{V_{t_j}})_j
for general scalars C_js has rank min(md,pq). The scalar is shared over the entire receiver block, as required by actual middle factors.

### Actual grid factors and limit matrices
Use (a-1) x (b-1) grid, omit p-1 cells H in one row t. The M good columns G split A,B with |B|=pu+d, |A|>=u. Take m distinct donor rows s != t; in each select u A marks and v B marks. Select q good receiver marks in row t. Use
    x_ij=e_i+alpha_ij e_*+eps_i delta_j e_t (donor rows),
    x_ij=e_i+alpha_ij e_* (other rows),
    z_ij=f_j+beta_i f_* (i!=t),
    z_tj=f_j+beta_tj f_*+sum_h gamma_jh f_Hh (j in G),
where delta=1 on B and 0 elsewhere. Outside t the beta_i are distinct row constants. At eps=0 the scalar cuts solve all nonmissing matrix entries uniquely in E coordinates u_i=F(e_i,f_*), v_j=F(e_*,f_j), w=F(e_*,f_*), tau_h=F(e_t,f_Hh). The same coordinates persist near zero.

For each donor s use f'_j=f_j+beta_s f_* for ALL ordinary columns, v'_j=v_j+beta_s w, tau'_h=tau_h+beta_s u_t, beta'_tk=beta_tk-beta_s(1+sum_h gamma_kh), nonzero. At zero, the conormal at (s,j) is parametrized by w,tau': v'=0, u_i=-alpha_ij*w for i!=t, and u_t=-alpha_tj*w-sum_h gamma_jh*tau'_h/beta'_tj. These follow from scalar cuts and tangency and suffice for both. With eps_s=0, even if other donor rows move, v'=0 still follows from row s alone. In general the row-s scalar cut and its tangency imply
    (alpha_sj-alpha_sk)v'_k+eps_s(delta_j-delta_k)F(e_t,f'_k)=0.
At k=j, v'_j=0. The cut and selected conormal systems have fixed nonzero pivot minors at zero, so the normalized p-dimensional conormal bases vary rationally and regularly; v'/eps_s has a regular extension at the joint origin. Its good-column derivatives at zero, up to a common sign and nonzero row factor beta'_tk, are
    (alpha_tk-alpha_tj)/(alpha_sk-alpha_sj),
    (gamma_kh/beta'_tk-gamma_jh/beta'_tj)/(alpha_sk-alpha_sj)
for w and tau'_h, multiplied by delta_j-delta_k. On missing columns the numerator is tau'_h with delta=0.

For a receiver at (t,j), exactly even when other rows move,
    v_k=-beta_tk*w-sum_h gamma_kh*v_Hh for k in G.
Indeed row-t cuts and the tangency at (t,j) imply F(e_*,z_tk)=0 for all k (distinct alpha_t). At zero its free coordinates are w,v_H: u_t=-alpha_tj*w, tau_h=-alpha_tj*v_Hh, and each other u_i is solved by the tangent equation at z_tj, with nonzero coefficient beta_tj-beta_i(1+sum gamma_jh). Thus its dimension is p, and this normalized basis also persists near zero. In the donor-s chart its good v' row in these coordinates is
    g_sk=(beta_s-beta_tk,-gamma_k1,...,-gamma_k,p-1),
independent of receiver label.

Divide each donor's v' coordinate rows by eps_s in its E by pK conormal matrix. At the joint zero, the B derivative rows are zero on B-selected columns; on A-selected columns their matrix D_s is (pu+d) by pu, given by the displayed derivatives. The other rows on B-selected columns form a square pv by pv block: C=a+2p-2 base/missing rows, M+C=E, |A|+C=pv. This square block is invertible on a nonempty open: for this donor individually specialize beta'_tk=-1, alpha_sk=xi_k, alpha_tk=xi_k^(pv), gamma_kh=xi_k^(hv), with distinct generic xi. The pv divided differences (X^(hv)-xi_j^(hv))/(X-xi_j), h=1,...,p and j among v B-selected marks, form a basis of degree <pv polynomials by descending degree blocks with Vandermonde pivots. The C fixed functionals are independent: a-1 on w coefficients (constant, xi_j, a-3 generic rows), two per tau family (constant and 1/(xi_j-xi_Hh)), and the u_t row, independent since on a tau family it adds xi_j^(hv), a third independent rational function on v>=3 general points. The |A| independent polynomial evaluations complete these C functionals. This is the preceding missing-grid witness, with the larger B count. The beta'_tk=-1 specialization is used separately for each donor's open, not imposed simultaneously. Hence the square-block opens coexist.

### Pole construction, simultaneous rank
Choose p distinguished B positions. Assign each of the m donors d distinct colors by successive length-d blocks of the periodic sequence 1,...,p,1,...; the color counts N_h differ by at most one. Let I_s consist of the d corresponding distinguished B positions for s. Partition B\I_s into u groups of p positions, each assigned to a different A-selected mark j. Keep alpha_sj distinct and let alpha_sk for its assigned group tend to alpha_sj with nonzero distinct first-order offsets. Keep the I_s positions separated. The p columns for j have a leading pole block on those p rows; its numerator is the differences from j of the p-dimensional vectors
    (alpha_tk,gamma_k1/beta'_tk,...,gamma_k,p-1/beta'_tk).
Each block is generically invertible (these vectors may be prescribed independently for one donor, e.g. with beta'_tk=1). All such determinants are nonempty opens of the same parameter space. After rescaling the pole rows the pivot submatrix tends to invertible block diagonal, while the other rows of the unscaled matrix stay bounded. Thus col(D_s) tends to the coordinate space on B\I_s, and ann(D_s) to coordinate covectors on I_s. The alpha_s parameters are independent between donor rows.

Choose beta_s distinct but near a common beta_0 and generic beta_tk,gamma so the p vectors (beta_0-beta_tk,-gamma_k) at distinguished positions are independent. In the common-beta limit the residual restrictions are exactly the assigned color subspaces in a common basis, for every receiver. Take the q by m coefficient matrix C with all minors nonzero. The map splits by color; its rank is sum_h min(q,N_h)=min(pq,md). It persists for distinct nearby beta_s and nonzero small pole parameters. This proves a nonempty open for the D_s ranks and simultaneous restriction rank, intersected with the separate square-block opens by irreducibility.

In the scaled conormal matrix the complementary square block is invertible, so the annihilator of its limit consists exactly of covectors supported on B annihilating D_s, dimension d. A regular normalized kernel basis exists by a nonzero minor. Returning to the actual U* and multiplying those basis vectors by eps_s gives the limit B-row covectors in the v'_s chart. Their restriction to receiver bases tends to the corresponding pairing with g_sk. Therefore for small nonzero actual eps_s the required rank holds. All factors are actual shared factors; no free tangent coefficients were invented. Relabelling and finite intersections of nonempty opens establish the local lemma for any disjoint mark sets, and simultaneously for all groups needed in a fixed finite format.

## All-c proof
Quotient the full tangent span by P tensor Y with P=span(x_i tensor z_i) of dimension n. Remaining arms are R_i tensor y_i in U* tensor Y, R_i=ann(V_i), dim L. Any <=K conormals are independent by the lemma, hence two R_i sum to U*. For c>=n use distinct y_i to obtain nL quotient rank; for n>=2c use two per coordinate to fill cE. Otherwise D=n-c donor pairs and S=2c-n singleton receivers give base DE+SL. For each donor Q=R_1 intersect R_2 has dimension L-p=p(K-2)+d. Add a linear combination of receiver coordinate vectors to one of its two middle factors. Differences of equal donor directions in Q now give the same vector with these scalar coefficients to the receiver coordinates, with zero donor projection. The private receiver base directions and the surjective donor projections persist.

Assign g=K-2 private receivers per donor if available; the induced Q map to these quotients is surjective by independence of the K conormals. Its kernel is ann(H_s), dimension d. If S<Dg use just enough private receivers. Otherwise group donors into blocks of m0=p/gcd(p,d) and a last smaller block; by (2) each fits the local lemma. Each complete group recovers m0*d/p whole shared receivers, the last recovers floor(md/p) whole receivers and, if needed, the remaining partial receiver. If fewer shared receivers are present use only those needed. Therefore added rank is exactly min(pS,D(L-p)), quotient rank min(cE,nL), total min(abc,n*(L+c)). No slack or c congruence required. Even if (2) fails, any partition into groups of size <=min(a-2,p) whose total floor(md/p) covers S-Dg suffices for full recovery. The convenient domain follows from v=floor(pK/(p+1))>=a-1, (p+1)u<=K+p and (p-1)b>=a+3p^2-p-1.

For official H3 require n=ceil(abc/(L+c)), or floor((n-1)L/(E+1))+1<=c<=floor(nL/E), intersect b<c<(a-1)(b-1). Full tangent rank at this n gives a nonzero abc-row Jacobian minor of degree <=2abc, hence by iterated interpolation a nonzero evaluation on {0,...,2abc} in every factor coordinate. This supplies exactly D=2abc+1 of official H3.

## Observations and limitations
24/24 exact actual-grid regression checks over F_1000003 (p=2..6; full and partial shared recovery); five exact original-quotient block eliminations at expected rank passed: (4,12,23) 414/414, (5,14,42) 840/840, (5,15,43) 946/946, (5,23,67) 2144/2144, (5,33,99) 4356/4356. Arithmetic comparison only to previous direct donor rule plus p=2 correction: axes<=50 +444 (17 perfect budgets), axes<=100 +3831 (74 perfect budgets), +3742 of the latter for p>=3. These are not literature-wide novelty claims or H3 completion percentages. No numerical certificate used in the proof. Remaining: outside (1) and insufficient donor rows (2); full H3 still open. No Lean, formal checker, independent referee, full H2 re-audit or official submission.

Sources: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 (parent exact target, H3.R1.H1 proved, H3.R1.H2 open; child page inaccessible this run); https://lefttosolve.com/a/mattdorman?kind=batch (PR 186426 merged 2026-12-11); https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 .
