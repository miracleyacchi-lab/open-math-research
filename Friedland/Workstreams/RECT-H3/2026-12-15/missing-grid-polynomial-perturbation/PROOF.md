# RECT-H3: missing-grid polynomial perturbation, arbitrary p and paired donors at p=2

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Fixed predecessor 664635d275e33597296b0412a112fd89b5cc26ed. Comparison to main: four commits, eight added paths, all Erdos1052. Partial paper proof; not full H3. No H2 or prior unproved interpolation lemma is used. Earlier direct donor bound at 40f3335b9110bd15f6e98f8acf70759431ea9c46 is used only for comparison.

## Theorem 1 (exact conormal-sum rank)

Let 4<=a<=b, 2<=p<b, L=a+b-2, E=L+p, n=(a-1)(b-1)-p+1=ab-E. For n general pairs (x_i,z_i), let U be the bilinear forms vanishing at all pairs; V_i consists of F in U also satisfying F(x_i,-)=F(-,z_i)=0. Then dim U=E and dim V_i=p, by independent generic scalar rank-one cuts (also on the own-mark quotient). For K put M=b-p, u=ceil(K/(p+1)), v=K-u. If

    2<=K<=M, u<=v<=p*u, v>=a-1, M>=(p+1)*u,

then any K labelled marks satisfy dim(sum V_i)=min(p*K,E). If the criterion holds at floor(E/p) and ceil(E/p), it holds in this conclusion for every subset size by monotonicity. In particular b >= (p+1)*(a+2*p) guarantees both thresholds: v=floor(p*K/(p+1))>=floor((a+b-1)/(p+1))>=a-1 at the lower threshold, while (p+1)*u<=K+p and b-p>=ceil(E/p)+p follow from (p-1)*b>=a+2*p*p+2*p-3. The explicit criterion is sharper.

Proof. Write l=a-1,m=b-1. Start with the l*m grid but omit p-1 cells in row t, columns H. The other M columns are G. Fix row s!=t, partition G=A union B, |B|=p*u, |A|=M-p*u. Select u row-s marks in A and v in B. Put delta=0 on A,H and 1 on B. Choose distinct xi_j; let alpha_sj=xi_j, alpha_tj=xi_j^(p*v), gamma_jh=xi_j^(h*v), h=1,...,p-1. Other alpha_ij are free. Use distinct row constants beta_i with beta_s=0,beta_t=-1. The actual factors are

    x_ij=e_i+alpha_ij e_*+epsilon*delta_j e_t for i=s,
         e_i+alpha_ij e_* otherwise;
    z_ij=f_j+beta_i f_*+sum_h gamma_jh f_{H_h} for i=t,j in G,
         f_j+beta_i f_* otherwise.

At epsilon=0 the n scalar cuts solve all nonmissing interior entries uniquely, with free coordinates u_i=F(e_i,f_*), v_j=F(e_*,f_j), w=F(e_*,f_*), tau_h=F(e_t,f_Hh). This identification of U with C^E persists near zero. For a selected mark (s,j), its two tangencies at zero give all v_k=0 (distinct xi and beta_s=0), u_i=-alpha_ij*w for i!=t, and u_t=-alpha_tj*w+sum_h gamma_jh*tau_h. These equations suffice, so w,tau are p free coordinates. The own-mark tangent annihilator minus n-1 cuts has dimension at least p; the invertible minors at zero imply dimension p and rational regular normalized bases near zero.

The row-s scalar equation is F_sk=-xi_k*v_k-epsilon*delta_k*F_tk. Its own tangent equation at (s,j) gives
    (xi_j-xi_k)*v_k+epsilon*(delta_j-delta_k)*F_tk=0.
For k!=j the derivative of v_k at zero is -(delta_j-delta_k)*F_tk(0)/(xi_j-xi_k), and v'_j=0. At zero,
    F_tk=(xi_k^(p*v)-xi_j^(p*v))*w
            +sum_h (xi_j^(h*v)-xi_k^(h*v))*tau_h  (k in G),
    F_t,H_h=tau_h.

All v rows are zero at base; divide them by epsilon in the matrix of normalized conormal basis columns and take the regular limit. For the u A-selected marks, good derivatives are supported on B and are evaluations, up to sign, of p*u polynomials
    Q_d(X,xi_j)=(X^d-xi_j^d)/(X-xi_j),
    d=v,2v,...,p*v.
They are independent: descend through the degree blocks, using the highest u coefficients of each block (a Vandermonde matrix), with no contribution from lower blocks since v>=u. Generic evaluation at the p*u B coordinates is injective. In general, evaluations span the dual of any space of polynomials, so successively chosen generic evaluations have maximal rank. On B derivative rows the B-selected marks contribute zero. A-selected marks also have zero derivative on A and H. Thus these rows pivot all p*u A columns.

For the v B-selected marks the same argument with v coefficients per block gives a basis of polynomials of degree <p*v. On A the derivatives are generic evaluations. Their remaining rows (base u,w,tau plus missing v derivatives) are C=a+2p-2 fixed linear functionals, independent of xi in A. These C are independent: on w coefficients take sum w_j, sum xi_j*w_j, and the a-3 free alpha rows (a-1 independent rows since v>=a-1). On each tau family take sum tau_jh and sum tau_jh/(xi_j-xi_Hh), two independent rows. The last row u_t is -sum xi_j^(p*v)*w_j+sum xi_j^(h*v)*tau_jh. Its restriction on any tau family is independent of those two rows: the rational functions 1,1/(X-xi_Hh),X^(h*v) are independent, hence generically independent on v>=3 distinct inputs. All these conditions are nonempty opens. Quotient the polynomial dual by the span of these C functionals. Evaluations still span the quotient, so |A| general evaluation rows with the C fixed rows have rank min(p*v,|A|+C). The nonempty opens for both groups coexist on the same irreducible parameter space; no independent substitution of shared factors. Since M+C=E, the scaled limit matrix has rank p*u+min(p*v,M-p*u+C)=min(p*K,E). A nonzero minor persists for nonzero epsilon. Relabelling and finite intersection of nonempty opens give every K subset.

## Theorem 2 (direct tensor consequences)

Assume independence at K>=3 with K*p<=E, E<=2L-2. Let g=K-2. Quotient the full tangent span by P tensor C^c, where P=span(x_i tensor z_i), supplied by the actual middle arms. In W=U* the other two arms of mark i give R_i tensor y_i, R_i=ann(V_i), dim R_i=L. For c<=n<=2c put D0=n-c donors (two marks per coordinate), S=2c-n receivers (one mark each). Each donor fills W because its two V's are independent. Their R intersection Q has dimension E-2p=L-p. Assign up to g receivers to each donor and add their coordinate vectors to one of its two y factors. The exact difference of equal w in the two R's puts w in every assigned receiver and zero in the donor. Q -> direct sum of assigned W/R_i is onto: its dual adds the receiver V's modulo the two donor V's, injective by Theorem 1. Projection onto donor coordinates remains onto; the receiver R_i remain present. Thus residual dimension <=p*max(0,S-D0*g). All group opens coexist, and H3 follows if S<=D0*g.

When p divides L and Theorem 1 applies at K=E/p, g=(L-p)/p and the residual upper bound equals the dimension lower bound. For c>=n assign distinct middle directions; for n>=2c two marks per coordinate give full quotient. Therefore at this fixed n, for EVERY c>=1 the full tangent rank is min(abc,n*(L+c)). In particular this holds in the convenient long range above when p divides L.

In H3 n=r=ceil(abc/(L+c)); the exact interval for a given p is
    max(b+1,floor((n-1)*L/(E+1))+1) <= c <= min((a-1)*(b-1)-1,floor(n*L/E)).
A nonzero abc-row actual Jacobian minor has total degree <=2abc. Iterated univariate root counting supplies a nonzero point in {0,...,2abc} in every factor coordinate BEFORE the universal tensor. This matches official D=2abc+1 and quantifier order.

## Theorem 3 (p=2: all c, including indivisible capacities)

For every a>=4,b>=2*a+8 and n=(a-1)*(b-1)-1, the sum of n general full tangents has dimension min(abc,n*(a+b+c-2)) for every positive c. No parity or divisibility condition. Even L follows from Theorem 2: K=E/2 satisfies the criterion (v>=a-1, b-2>=K+2>=3u). For odd L write E=2k+1=a+b, u=ceil(k/3),v=k-u,M=b-2. The bound ensures v>=a-1,v>u,M>=3u+2 (since b-2>=k+4 and 3u<=k+2). Theorem 1 applies to both k and k+1.

We prove a stronger property than uniform sum ranks: for any two disjoint k-mark sets J1,J2 and another mark *, their hyperplanes H_i=sum_{j in Ji} V_j have distinct intersection lines with the two-dimensional V_*. Equivalently the normals restrict independently to V_*.

Use three distinct rows s,s',t of the missing grid, with one cell missing in t. Fix beta_s=0,beta_s'=B0!=0, all other non-t rows with distinct constant betas. Allow row-t beta to vary with its good column. Select k marks in row s for J1, k in row s' for J2, and an extra good row-s' mark for *. Perturb s and s' toward e_t with separate parameters epsilon,eta and independent 0/1 column indicators. In each row choose partition A,B with |B|=2u+1, |A|=M-2u-1>=u+1, select u marks in A and v in B; the receiver is in an extra A column of row s'. Indicator zero on A and missing column, one on B.

With eta=0, the row-s chart proof of Theorem 1 uses beta_t=-1, polynomials of degrees v,2v. The scaled limit for J1 has E-1 independent columns: B derivative rows (2u+1) have rank 2u on A-selected marks and zero on B-selected marks; the remaining |A|+C=2v rows have rank 2v on B-selected marks. The unique normal q1 is supported on the B derivative rows. Its component sum is nonzero because the constant polynomial 1 is independent of those 2u divided differences (v>u, descend through the top u coefficients in each degree block, all of degree>=1). Generic evaluations at 2u+1 positions are independent on the augmented space. Rank E-1 and nonzero sum of v-components of the limit normal are nonempty open conditions in free grid parameters.

With epsilon=0 use the row-s' chart f'_j=f_j+B0*f_* for every ordinary j including the missing one, f_* unchanged. Then row s' has beta=0 and row-t coefficient of f_* becomes beta_tj-B0*(1+gamma_j). Specialize beta_tj=B0*(1+gamma_j)-1 for this witness, so the proof of Theorem 1 applies again. The limit for J2 has rank E-1 with normal supported on B derivative rows. The receiver's pure missing-coordinate column (w=0,tau'=1) on those rows is, up to sign, Q_v(X,xi_*), independent of the 2u polynomials by the top u coefficients of the degree 2v family and top u+1 coefficients of the degree v family. Thus the limit normal has nonzero pairing with this receiver column. This is another nonempty open. The two specializations of beta_tj were only witnesses for nonempty opens, not simultaneous constraints. Irreducibility gives a common parameter choice.

For eta=0 and epsilon small nonzero, H1 has normal in scaled coordinates v/epsilon tending to q1 (normalize a nonzero cofactor). The unperturbed row-s' receiver satisfies v_j=-B0*w exactly even with s perturbed, since its own row equations are unchanged. In original coordinates the normal has v part q1_v(epsilon)/epsilon and bounded base part. Its value on w=1 is dominated by -B0*sum(q1_v)/epsilon, nonzero, whereas on w=0 it is bounded. Hence the intersection line H1 cap V_* tends to w=0 as epsilon->0.

For H2 use the shifted chart v'=v+B0*w, tau'=tau+B0*u_t. All its selected normals and the receiver satisfy v'=0 when eta=0 even with epsilon nonzero. The normalized free-coordinate bases and eta derivatives are rational regular near (0,0), by invertible cut/tangent minors and the conormal dimension lower bound. Dividing v' rows by eta thus gives a regular limit depending continuously on epsilon. The nonzero limit cofactor and its nonzero pairing with the receiver's w=0 basis persist for small epsilon. The limiting H2 intersection line as eta->0 therefore stays away from w=0 as epsilon->0. Choose epsilon small nonzero, then eta small nonzero: the two lines are distinct. Both perturbations are actual shared factors. Relabel and intersect the finitely many nonempty opens for all J1,J2,*.

Now q=L-2=2g+1 with g=(L-3)/2=k-2. Each donor covers g private receivers; after their corrections the residual donor line is ann(H_i), where H_i includes its two donor marks and g private marks. Pair two donors and add a shared receiver. The residual lines project independently onto its two-dimensional quotient by the preceding property, so a pair covers exactly 2g+1 receivers. With D0 donors this covers floor(D0*q/2) receivers. If more remain and D0 is odd, the residual unpaired line fills one dimension of another receiver (its V plus H_i spans U by the k+1 rank formula). If fewer receivers, use only needed private and paired allocations. Thus recover precisely min(2S,D0*q) dimensions and obtain the expected quotient rank, both sub- and superabundant. Outside c<=n<=2c use Theorem 2. This proves Theorem 3.

Uniform sum rank alone would not suffice: in U=A0 direct sum B0 of dimensions k,k+1 take V_i=a_i direct sum b_i with generic lines in the two factors. The ranks are min(2K,E) but any k-mark hyperplane meets any other V_* in the same a_* line. The ordered two-row perturbation avoids exactly this obstruction.

## Checks, limits, and sources

Exact F_1000003 regressions: 16 threshold cases p=2,...,7 passed both derivative and actual shared-factor conormal ranks. Six two-row actual grid cases passed independent paired restrictions. Two original formats requiring sharing, (4,25,66) and (5,18,61), passed exact block elimination of actual quotient arms, ranks 1914/1914 and 1403/1403. Initial dense elimination stopped at time limit; no dense success claimed. The proofs do not depend on the tests.

Arithmetic: compare ONLY previous direct donor g=min(a-2,floor(E/p)-2) to allowing Kmax-2, Kmax=min(floor(E/p),(p+1)*floor((b-p)/(p+1)),b-p) if admissible, plus Theorem 3. Axes<=50: 701907 strict p>=2 formats; old 85225, grid 93048 (+7823, 60 perfect budgets), pair +36, combined +7859. Axes<=100: 11870853 strict formats; old 1070967, grid 1142555 (+71588, 211 perfect), pair +234, combined +71822. Counts are not novelty relative to all prior work, nor overall completion percentage. Detailed local proof and replay files retain the regression logs.

Remaining: p=2 outside long bound, p>=3 rounding and conormal independence outside explicit criterion, and full H3. No H2 changes, Lean, third-party audit, literature-wide novelty claim, or official submission. Official target checked at https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 (H3.R1.H1 proved, R1.H2 open); public merge record PR 186426, 2026-12-11, https://lefttosolve.com/a/mattdorman?kind=batch . Literature: https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 .
