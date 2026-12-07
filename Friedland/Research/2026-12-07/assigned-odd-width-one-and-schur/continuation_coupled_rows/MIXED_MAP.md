# The actual omitted mixed-arm map and one coupled local rank calculation

2026-12-07. This note continues `ODD_PARTIAL_RANK.md`. It writes the remaining map using the actual pure-strip solves. It also proves a local rank lemma for its exceptional-component interpolation model. It does not claim injectivity of the full mixed map or an odd-format analogue of the even dynamic ownership transfer.

## 1. Exact finite-parameter map

Keep the notation `a=2t+3`, `1<=h<=t`, `W=2q`, `m=h+W`, `r_0=aq`, and **integer `k>=0`**. Set

`A_res=h^2-(2(t-h)+1)q-k`.

On the nonempty determinant open used in the partial-rank proof, all head entries and strips are uniquely reconstructed from each first-summand core tensor. Let `N_i` denote the allowed core tensors for summand `A_i`: they satisfy the actual pure compatibility equations and all marked radial equations. These are actual parameter-dependent linear subspaces, not freely chosen residual planes. Generically

`dim N_0=3[A_res]_+`, and `dim N_i=2[A_res]_+` for `i>0`.

Write `R_i(F_i)` for the unique reconstructed full conormal tensor from `F_i in N_i`. For marked point `l`, decompose its genuine first factor as `x_l=sum_i x_il`, and keep its actual core factors `y_l,z_l`. The omitted long arms are the map

`Phi: direct_sum_i N_i -> direct_sum_(l=1)^k ((B/<y_l>)^* direct_sum (C/<z_l>)^*)`,

with components

`Phi_l^B(F)(b)=sum_i R_i(F_i)(x_il,b,z_l)`,

`Phi_l^C(F)(c)=sum_i R_i(F_i)(x_il,y_l,c)`.            (1)

The quotients are legitimate because all first arms have already imposed `F_i(A_i,y_l,z_l)=0`. Thus the directions `b=y_l` and `c=z_l` give zero automatically. The target of (1) has dimension exactly `2k(m-1)`. The original full conormal is **exactly** `ker Phi`, so

`corank(full original Jacobian)=a[A_res]_+ - rank Phi`.      (2)

For expected `r=r_0+k`, the identity `a A_res=2k(m-1)-sigma` from the partial theorem is only a capacity identity. Equation (1), not a dimension count, is the missing injectivity problem.

For core directions `b,c`, (1) needs no reconstruction:

`Phi_l^B(F)(b_core)=sum_i F_i(x_il,b_core,z_l)`,

`Phi_l^C(F)(c_core)=sum_i F_i(x_il,y_l,c_core)`.

## 2. Exact paired-component head entries, including the tail correction

In pair `i` and head block `b`, let the actual pure head matrices be `P_ib,Z_ib`, and their core-tail matrices be `U_ib,V_ib`, each with two columns. In the pair's own long-factor basis the strips are

`T_i(y_it,core)=w_it phi_it`, `T_i(core,z_it)=w_it psi_it`,

where `w_it` annihilates its own two-dimensional pure first factor. The strip covectors are obtained from the actual invertible pure interpolation system and are linear functions of `F_i`.

For a global head direction `b_head`, put `alpha=P_ib^(-1)b_head`. Its exact contribution to the marked `B` arm is

`sum_t alpha_t w_it(x_il) phi_it(z_l) - F_i(x_il,U_ib alpha,z_l)`.     (3)

For a global `C` head direction `c_head`, put `beta=Z_ib^(-1)c_head`. The exact contribution is

`sum_t beta_t w_it(x_il) psi_it(y_l) - F_i(x_il,y_l,V_ib beta)`.        (4)

The subtracted core-tail terms are essential. They come from expressing a global head vector as the corresponding own pure head vectors minus their core tails. Omitting them would change the actual mixed map.

## 3. Exact exceptional-component head entries

Normalize a three-point block as in Section 3 of the partial proof. Its first-factor basis is the column matrix `X_b`. Its first two tails are zero, and the third tails are `u_b,v_b`. The same normalization is available on a generic open by blockwise head basis changes, a global triangular head-to-core basis change, and harmless rescaling of the three rank-one points.

For mark `l`, put `xi_bl=X_b^(-1)x_0l`. Let `F_jb` denote the core tensor evaluated on column `j` of `X_b`. Denote its reconstructed strip covectors by `phi_jb,psi_jb`. For a head vector `(alpha,beta)` in the `B` block, the exceptional contribution to (1) is

`xi_1 beta phi_1b(z_l) + xi_2 alpha phi_2b(z_l)`

`+ xi_3[(alpha-beta)phi_3b(z_l)-beta F_3b(u_b,z_l)]`.                 (5)

For a head vector `(gamma,delta)` in the `C` block it is

`xi_1 delta psi_1b(y_l) + xi_2 gamma psi_2b(y_l)`

`+ xi_3[(gamma-delta)psi_3b(y_l)-delta F_3b(y_l,v_b)]`.               (6)

These follow directly from the exact strip identities in the partial proof. In particular, `xi_bl` is NOT an independently selectable first-factor coefficient for each block: all blocks use the same actual `x_0l`, transformed by their actual `X_b`. The projected factors in (5) and (6) likewise come from the same actual `y_l,z_l` that define the radial equations and the core arms.

Equations (1), (3)–(6), together with the actual pure compatibility matrices, give a concrete reduced matrix for the missing problem. A verifier can first compute a basis of each `N_i`, solve the same strip matrices on that basis, and then assemble only `Phi`. No independent-plane assumption is required.

## 4. The coupled four-row model in one head block

Use the explicit interpolation witness of the partial proof, take the curvature parameter to zero first, and then the interpolation tail scale `eta` to zero. The curvature relation removes the product `U_1 tensor V_1`. For the remaining `n=h-1` diagonal product slots, write

`D_j(F)=F(U_j,V_j)`, `j=2,...,h`.

The `B`-head rows (after division by `eta`) have coefficient planes

`P(xi)=span{(0,-xi_2,3xi_3),(-xi_1,0,-3xi_3)}`

and use the coordinate vector `z` of `z_l` on `V_2,...,V_h`. The `C`-head rows have plane

`Q(xi)=span{(0,-2xi_2,4xi_3),(-xi_1,0,-4xi_3)}`

and use the coordinate vector `y` of `y_l` on `U_2,...,U_h`. Thus the four-row space of one marked label is

`P(xi_l) tensor z_l + Q(xi_l) tensor y_l` inside `F^3 tensor F^n`.  (7)

Both planes depend on the SAME `xi_l`; the two second-factor vectors are the two genuine projected mark factors. This dependence is preserved below.

### Coupled local rank lemma

For independently generic labels `(xi_l,y_l,z_l)`, `l=1,...,k`, with each `xi_l` in `(F^*)^3` and `y_l,z_l` in `F^n`, the exact generic rank of the sum of (7) is

`min(3n,4k)`.                                                    (8)

This includes `k=0` and `n=0`.

Proof. The normals to the two planes may be chosen as

`p_l=(3xi_2xi_3,-3xi_1xi_3,-xi_1xi_2)`,

`R p_l=(4xi_2xi_3,-2xi_1xi_3,-xi_1xi_2)`,

where `R=diag(4/3,2/3,1)`. The map from `xi_l` to the projective line `p_l` is dominant on a dense torus. For generic independent labels, every subset of at most three vectors from the list `{p_l,Rp_l}` is linearly independent. Indeed there are at most two from any one label; for one such pair they are independent because `R` has distinct eigenvalues, and a vector from an independent label avoids their plane. Three vectors from distinct labels are also generically independent. All finitely many conditions coexist.

If `2k<=n`, the generic vectors `y_l,z_l` are independent. The spaces in (7) are then a direct sum of `2k` two-dimensional spaces, giving rank `4k`.

Suppose `2k>n`, and set `d=2k-n`. A tensor in the annihilator is a linear map `F:F^n -> F^3` such that

`F z_l=b_l p_l`, `F y_l=c_l R p_l`

for scalar unknowns `b_l,c_l`. The `n by 2k` matrix with columns `z_l,y_l` has rank `n`, with a generic `d`-dimensional relation space independent of the `p_l`. Let its relation matrix have row vectors `v_1,...,v_(2k)` in `F^d`. The existence condition on the `2k` scalars is a matrix whose columns are `p_l tensor v_(2l-1)` and `R p_l tensor v_(2l)`.

That matrix has generic rank `min(2k,3d)`. To witness this, partition the selected columns into groups of at most three and set their `v` vectors to distinct coordinate basis vectors. The corresponding `p` vectors in each group are independent by the preceding paragraph. If `2k>3d`, use three columns for each of the `d` groups and ignore the others for the witness minor. If `2k<=3d`, distribute all columns into `d` nonempty groups of at most three; this is possible because `d<=2k`. The relation matrix itself has full rank `d` in these witnesses. Nonzero minors prove the claim generically.

The annihilator therefore has dimension `2k-min(2k,3d)=[3n-4k]_+`, proving (8).

## 5. Scope of the local lemma

Equation (8) is a rank statement on the `3n` diagonal evaluation slots of a single exceptional head block. If these product classes inject into the actual matrix quotient left by the common pure evaluations and marked radial products, the same rank is retained in that quotient. A sufficient generic condition in the common-evaluation model is that the quotient dimension is at least `n`: the rank-one products defining the quotient have independent images modulo the fixed diagonal span until saturation. The distinguished curvature product `U_1 tensor V_1` is outside the span of the remaining `n` slots.

This qualification must be checked in any proposed application. The local lemma does not assert that these `3n` evaluations remain independent after an arbitrary correlated pure compatibility system. It also does not permit independently choosing `xi_bl` or the mark factors for different blocks. The other first-factor components contribute to the same mixed head equations, and the mixed core equations remain present.

Accordingly (8) gives a proved coupled local row calculation and an explicit actual-map target. It is not a proof that `Phi` in (1) is injective, and it is not a full odd-axis closure. No additional broad numerical scan is used for this lemma; its proof is the rank calculation above.
