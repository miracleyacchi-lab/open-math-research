# RECT-H3: uniform conormal lines at the critical mark count

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Paper-level partial proof, not the whole conjecture. Fixed comparison base 0f2f7ac7d648c33323414077eaeeae345749a62d; earlier overlap repair 40f3335b9110bd15f6e98f8acf70759431ea9c46. The latter's group-size restriction is removed here for residual dimension one. No H2 lemma, previous local interpolation theorem, or numerical certificate is a proof dependency. Concurrent exact-rational and odd-endpoint ledgers were read (ledger blob SHAs d87ed305e2651f2688edb207b8111b2a7cf82e05 and f14bd9c5dfa45dab2abcc8f356e600c35a2a886a). They concern independent-mark blocks; the present argument does not require independence of the selected first/second factors.

## 1. Uniform conormal lines

Let X,Z have dimensions a=l+1,b=m+1 over C, 3<=l<=m. Take n0=lm general labelled pairs (x_t,z_t). Let U be the bilinear forms F vanishing at all pairs, and V_t the subspace of U with F(x_t,-)=F(-,z_t)=0. Set L=l+m and E0=L+1. Then dim U=E0, dim V_t=1, and **every subset of at most E0 distinct lines V_t is independent**.

Proof. Index the pairs by (i,j) in [l]x[m]. Start with x_ij=e_i+alpha_ij e_*, z_ij=f_j+beta_ij f_*, where * denotes last coordinate. Take distinct alpha entries within each row and distinct beta entries within each column. Use u_i=F(e_i,f_*), v_j=F(e_*,f_j), w=F(e_*,f_*) as coordinates on U. The scalar cuts independently solve

    F_ij=-beta_ij u_i-alpha_ij v_j-alpha_ij beta_ij w.

At (i,j), tangency gives u_i=-alpha_ij w and v_j=-beta_ij w. For k!=j the remaining row equation is (alpha_ij-alpha_ik)(v_k+beta_ik w)=0; the column equations are its transpose. Thus each line has normalized w=1 vector N_ij=(-alpha_{.j},-beta_{i.},1). Their span S0 is the direct sum of alpha-column differences in the u-coordinates, beta-row differences in the v-coordinates, and one vector with w=1. Its generic dimension is min(l,m-1)+min(m,l-1)+1. Every rectangle relation N_ij-N_ij'-N_i'j+N_i'j'=0 holds at this grid.

Deform actual factors. The coefficient matrix on the lm interior entries remains invertible near zero. Each V_t remains a line: its defining conditions have maximum possible rank ab-1 since the t-th scalar cut follows from tangency; at the grid this rank is achieved. Its unique normalized w=1 vector is rational and regular near zero. To obtain full span, it suffices to make the derivatives of relations span U/S0 (using the same free coordinates): keep vectors giving a basis of S0, and add the relations divided by the deformation parameter. Their limits are independent.

### Rectangular m>l

Fix distinct rows s,t and change every x_sj to e_s+alpha_sj e_*+epsilon delta_j e_t, leaving all other factors fixed. The modified scalar equation at (s,k) is

    F_sk=-beta_sk u_s-alpha_sk v_k-alpha_sk beta_sk w
         -epsilon delta_k(F_tk+beta_sk u_t).

For the normal at (s,j), the column equations give v_j=-beta_sj and u_i=-alpha_ij (i!=s), while u_s=-alpha_sj-epsilon delta_j u_t. Substitute into F_sk+alpha_sj v_k+epsilon delta_j F_tk=0:

    (alpha_sj-alpha_sk)(v_k+beta_sk)
      +epsilon(delta_j-delta_k)(F_tk+beta_sk u_t)=0.

At zero this yields, for k!=j,

    v'_k=-(beta_tk-beta_sk)(delta_k-delta_j)(alpha_tk-alpha_tj)/(alpha_sj-alpha_sk),
    v'_j=0.

Normals in rows other than s have unchanged v-coordinates. For every normal in column j the only u-derivative is u'_s=delta_j alpha_tj: in row s use the last-column tangent equation; in another row i use F_sj+beta_ij u_s=0 and beta_ij!=beta_sj. Hence u-derivatives cancel in rectangle relations.

Let G_kj=(delta_k-delta_j)(alpha_tk-alpha_tj)/(alpha_sj-alpha_sk) off diagonal and G_jj=0. Relations using row s and one other row and arbitrary column differences have derivatives, up to sign, diag(beta_t.-beta_s.) G applied to sum_j c_j=0. This image has dimension m-1 generically: for the rank test choose distinct alpha_sj, split the columns into two sets of sizes floor(m/2),ceil(m/2), and let delta_j=alpha_tj be their 0/1 indicator. G is skew-symmetric with zero diagonal blocks and Cauchy off-diagonal blocks. For even m the square Cauchy block is invertible, because a kernel vector gives a rational function with s distinct poles, numerator degree <=s-1 and s distinct zeros. For odd m the s by s+1 Cauchy block has full row rank by square submatrices. Its kernel is one-dimensional, supported on the larger set, and has nonzero sum: a zero sum makes the numerator degree <=s-1 despite the s+1 poles, so the s distinct zeros again force zero. Thus G is injective on sum c_j=0 in either parity.

The nonzero rank condition is open, so restore distinct alpha_tj and generic full affine span of alpha columns in C^l (m>=l+1). Take beta_t.-beta_s. with all coordinates nonzero. Since l>=3 there is another freely variable beta row whose difference from beta_s can avoid the derivative hyperplane. Hence that hyperplane plus beta-row differences span C^m; the alpha-column differences already span C^l. The rectangle derivatives span U/S0.

### Square m=l

Both difference spaces have codimension one. Fix row s, column k, distinct row t, distinct column j0. Perturb just (s,k), adding epsilon e_t to x and epsilon f_j0 to z. Derivatives are additive. For the x-only change use delta_k=1, other delta_j=0 in the preceding formula. A rectangle relation with rows s,i!=s and columns j,j' both different from k has derivative a nonzero multiple of e_vk for general parameters. The two ratios (alpha_tk-alpha_tj)/(alpha_sj-alpha_sk) and its j' analogue differ on a nonempty open, as seen by taking alpha_tj=alpha_sj^2. The z-only derivative on that relation is zero by the transposed formula, since it avoids column k. Conversely a rectangle with columns k,j!=k and two rows both different from s gives a nonzero multiple of e_us, unaffected by the x-change. For generic beta and alpha these coordinate vectors are outside the corresponding difference hyperplanes. Thus the two relation derivatives span the two-dimensional quotient. All generic requirements are nonempty opens in the same irreducible parameter space. This also gives full span for the square case.

Since lm>=l+m+1 for l,m>=3, a full span supplies an E0-element independent subset. Permute the labels to obtain nonempty open rank conditions for every E0-element subset, then intersect the finitely many opens. This proves uniform independence, without a bound K<=min(a,b).

## 2. Exact full tangent rank at n0 marks for every c

For ANY positive integer c and n=n0, n general full Segre tangent spaces in X tensor Z tensor C^c have sum of dimension

    min(abc,n*(L+c)).

Let P=span(x_t tensor z_t) of dimension n, W=(X tensor Z)/P with W*=U, and R_t=V_t^perp in W, of dimension L. The actual middle arms supply P tensor C^c, independently of the middle factors y_t. The other arms modulo P supply R_t tensor y_t. The quotient rank is at most min(cE0,nL); we attain it.

If c>=n, put the n marks on distinct middle basis directions, giving nL. If n>=2c, place two distinct marks on each middle coordinate (pad remaining marks anywhere): distinct hyperplanes sum to W. Otherwise c<=n<=2c, use D0=n-c double (donor) coordinates and S=2c-n single (receiver) coordinates. Each double is full W at the base. Assign at most L-1=E0-2 receivers per donor, covering min(S,D0*(L-1)) receivers. For donor marks r,s choose y_r=e_donor+sum_{i in group} e_receiver_i, y_s=e_donor. For every w in Q=R_r intersect R_s, their exact difference puts w on every assigned receiver and zero on donor coordinates. The induced map Q -> direct sum W/R_i is onto: its dual adds the lines V_i modulo V_r+V_s, which is injective by uniform independence of at most E0 lines. The projection onto donor coordinates is still onto, and the original receiver R_i directions are present. Thus the quotient rank is at least cE0-max(0,S-D0*(L-1))=min(cE0,nL), and equality follows. This uses actual shared factors, with coefficient 1, not just a first-order surrogate. Add the dimension nc of P tensor C^c and use the open rank condition.

## 3. Application to the exact official H3

For 4<=a<=b<c<(a-1)(b-1), let r=ceil(abc/(L+c)) and p=ab-r-L. The preceding theorem proves ALL c with p=1, equivalently r=n0. For fixed a,b the exact interval is

    max(b+1, floor((n0-1)*L/(L+2))+1) <= c
       <= min(n0-1, floor(n0*L/(L+1))).

This is just n0-1<abc/(L+c)<=n0. The ordinary expected-rank inequality makes the tangent span full; no divisibility condition or shape-ratio restriction. If r>=n0+1 (p<=0), V_t=0 by independent generic scalar cuts on the tangent-annihilator space of dimension n0. Since ab>L+c implies r>c, one mark per middle coordinate suffices in the quotient, also giving full span.

A nonzero abc-minor of the actual Jacobian has total degree <=2abc. Repeated univariate root counting gives a witness in {0,...,2abc} for each coordinate. Fix x,y,z first, then solve the onto linear system for every T. This matches exactly Fin(2abc+1) and the official quantifiers.

For a perfect p=1 format n0 L=c(L+1), every independent-mark block along c would need K/h=(L+1)/L, hence h divisible by L and K>=L+1>min(a,b). The new theorem bypasses that obstruction.

## 4. General p: a sum lower bound beyond independent marks

For n<=n0 general marks let p=n0-n+1>=1 and E=L+p. Each V_t has dimension p (own tangencies leave n0 dimensions, then n-1 independent general cuts). For any K selected marks,

    dim(sum V_t) >= min(E,K+p-1).

Add p-1 general rank-one cuts, completing to n0 marks. They give a surjection from each V_t to C^(p-1) because its new kernel is a line. On the sum, the same map has rank p-1 and its kernel contains min(K,E0) independent lines by section 1. Rank-nullity proves the bound. Joint genericity implies it for generic original marks by openness. In particular K>=L+1 suffices to span U whenever that many marks exist. This is not the stronger min(Kp,E) formula for p>1 and does not close remaining donor capacity.

## 5. Regression and limits

Executed exact regression over F_1000003: grid (a,b): initial->perturbed ranks (4,4):5->7; (5,5):7->9; (7,7):11->13; (4,5):6->8; (4,6):6->9; (4,13):6->16; (4,20):6->23; (5,12):8->16; (6,19):10->24; (8,21):14->28. All 36 seven-mark subsets for 4x4 plus 12 sampled subsets each for 4x7,5x9,6x6 passed. Nine actual projected full Jacobians passed: 4x4x7,4x8x17,4x8x19,5x5x13,5x5x14,5x10x31,5x10x33,6x8x30,6x8x32. Arithmetic for all strict c and 4<=a<=b<=50: 12,966 p=1 triples of 726,620 total; 46 satisfy the earlier direct donor bound S<=(n-c)(a-2), hence 12,920 extend THAT rule, not necessarily new cases versus all prior research; 55 perfect p=1 triples. The mathematical proof has no finite verification dependency.

Still missing p>=2 for full H3: general subspace directness beyond independent marks and shared capacity/rounding. No Lean, official checker or submission, no H2 changes, no claim of literature novelty or independent referee validation. This run's official parent page showed H3.R1.H1 proved and H3.R1.H2 open; PR 186426 was confirmed merged 2026-12-11T09:43:12Z, merge 2bebd586f54a0a8c17f33664078a15ab4026038f. Sources: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; https://arxiv.org/abs/0805.3777 ; https://arxiv.org/abs/math/0607191 .
