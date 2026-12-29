# Odd high-residue concentrated full square: augmented three-extra elimination and repair

Characteristic-zero symbolic proof, no finite calculation, independent audit requested. Completes the remaining odd scalar residue t=h−2≥3 using the actual mixed-star augmentation of AOP-Concentrated-Odd-SelfDual-Mixed-Star-Augmentation.md. In fact the algebraic augmented matrix proof works for every t≥2 when n=t+3, h=t+2. Together with previously established nonexceptional scalar, self-dual, and t=0,1,2 proofs, this gives full concentrated h-slot squares at EVERY residue 0≤t<h (h≥2) after audit. Partial e<h not established here.

## 1. Actual augmented leading matrix

Use the genuine concentrated projected core and its actual physical tangent split, kernel/cokernel formulas, concurrent full-slice geometry including mixed star, and motion of extra pair marks exactly as in the preceding odd-self-dual source §§1–2. The same scalar hyperplane geometry P,p and lifts U_i realizes uniform row/source scaling and exact star relation θ_*=-Σ_{s ordinary} θ_s. Thus at the regular coalesced-extra leading coefficient (only that coefficient, never the invalid coincident initial tangent), full augmented repair matrix is
 F_{i}(θ,τ)=Σ_{s≠i}D_{is}(b_s−b_i)(α_i·θ_s)+diag(α_i)τ,
 where D_{is}=(x_s−x_i)/(λ_s−λ_i), i,s in n=h+1 vertices, Σ_i θ_i=0,
 θ_i∈C^t,τ∈C^t.
Here b_i and α_i are actual freely chosen extra relation row entries and X motion coordinates respectively; b_*=0 by translation if needed. D symmetric, nonzero on distinct scalar parameters. We prove this square of size nt injective in exactly n=t+3.

## 2. Eliminate active coordinates and isolate three-extra defect

Label t active vertices i=1,...,t, and three additional vertices u∈{0,a,b}, taking mixed star as e.g. a. Choose b_i=e_i, α_i=e_i^T at every active vertex. The extra α_u rows have all entries free nonzero. Initially b_0=b_a=b_b=0. Allow b_u arbitrary temporarily to compute exact elimination. Put B_u=Σ_l b_{u,l}. At active target i, components l≠i give exactly
 θ_{l,i}=−Σ_u (D_{iu}/D_{il}) b_{u,l} θ_{u,i}   (l≠i active).
The component i gives
 τ_i=Σ_u D_{iu}(1−B_u) θ_{u,i}.
Constraint Σ_i θ_i=0 gives own active coordinate
 θ_{i,i}=−Σ_u θ_{u,i}−Σ_{l≠i} θ_{l,i}.
These formulas solve all active variables and τ uniquely for the 3t extra variables θ_{u,i}, without any hidden constraint. They are exact simultaneous elimination of active equations and sum-zero condition, valid at all finite parameter values with D_{il}≠0. Remaining 3t equations are the extra targets:
 F_{u,l}=Σ_{s active}D_{us}(δ_{sl}−b_{u,l})(α_u·θ_s)
       +Σ_{v extra,v≠u}D_{uv}(b_{v,l}−b_{u,l})(α_u·θ_v)
       +α_{u,l}τ_l.
Here θ_s and τ are the just-solved expressions; δ_{sl} ordinary Kronecker delta.

At b_u=0, foreign active coordinates vanish, own θ_{i,i}=−Σ_u θ_{u,i}, τ_i=Σ_u D_{iu}θ_{u,i}. Thus extra equations decouple by component l:
 F_{u,l}=α_{u,l} Σ_v (D_{lv}−D_{lu}) θ_{v,l}.
For each l require the three D_{lu}, u=0,a,b, pairwise distinct nonzero. The 3×3 skew difference matrix has rank2 precisely (sum vs weighted sum independent); its kernel is spanned by nonzero triple k_l with
 k_{0,l}=D_{la}−D_{lb}, k_{a,l}=D_{lb}−D_{l0}, k_{b,l}=D_{l0}−D_{la}.
Every coordinate nonzero, and Σ_u k_{u,l}=Σ_u D_{lu} k_{u,l}=0. Its left null identical because skew; the actual extra rows include α_{u,l} weights, so their left null is k_{u,l}/α_{u,l}. Kernel parameters θ_{u,i}=k_{u,i} ξ_i; all active θ,τ then vanish. Thus exact initial kernel/cokernel dimension t, no other rank loss.

## 3. Perturb b_0 and compute induced residual

For an independent small parameter ε' perturb only extra relation vector b_0=ε' z with z=(z_1,...,z_t), every z_l nonzero; b_a=b_b=0, mixed star a therefore still zero. Keep actual α entries fixed. Differentiate the exact elimination at fixed initial extra kernel vector θ_{u,i}=k_{u,i}ξ_i. Let g_i=D_{i0}k_{0,i}≠0. The first variation is
 θ'_{l,i}=−z_l (g_i/D_{il})ξ_i for l≠i active,
 θ'_{i,i}=g_i ξ_i Σ_{s≠i} z_s/D_{is},
 τ'_i=−g_i ξ_i Σ_s z_s.
In extra target rows the derivative from active terms involves only s=l, because every initially active θ zero; it is D_{ul}(α_u·θ'_l). From explicit extra-source coefficient changes: for u≠0, term z_l D_{u0}(α_u·θ_0); for u=0, term −z_l Σ_{v≠0}D_{0v}(α_0·θ_v). Add α_{u,l}τ'_l.

Pair with left null k_{u,l}/α_{u,l} for each output component l. The variation θ'_{l,l} and τ'_l contributions cancel by Σ_u k_{u,l}D_{ul}=0 and Σ_u k_{u,l}=0. The diagonal l=i coefficient from the explicit extra-source terms is also zero exactly: it is proportional to k_{0,l} Σ_{u≠0}k_{u,l}D_{u0}−k_{0,l}Σ_{v≠0}D_{0v}k_{v,l}=0 by D symmetry. Thus induced residual matrix R has R_ll=0, and for i≠l its exact expression is
 R_li=−(z_l g_i/D_{il}) Σ_u k_{u,l}D_{ul}(α_{u,i}/α_{u,l})
      + z_l k_{0,i} Σ_{u≠0} k_{u,l}D_{u0}(α_{u,i}/α_{u,l})
      − z_l k_{0,l}(α_{0,i}/α_{0,l}) Σ_{v≠0}D_{0v}k_{v,i}.
Every coefficient here results from actual elimination and left-null pairing, not assigning arbitrary H rows. Only the first summand has a possible D_{il}^-1 pole; other terms stay regular if all active-to-extra scalar differences and extra-to-extra differences are nonzero.

## 4. Full residual via pair/triple scalar clusters and independent physical α

Partition the t active labels into groups of size two, with exactly one group of size three if t odd. This exists for every t≥2 (t odd≥3). Choose distinct scalar centers x_G for these groups, separately distinct x_u for the three extra vertices, none equal to group centers. Choose pairwise distinct λ values at all vertices, generically so at x_i=x_G the three D_{iu} are pairwise distinct nonzero for every active label i. This is a nonempty open: D_{iu}=(x_u−x_G)/(λ_u−λ_i), with nonzero numerators; equality for two different extras is a proper polynomial condition in independent λ_u,λ_i. Now set x_i=x_G+δ y_i, y_i distinct inside each group, δ→0. For same-group active i,l, D_{il}=δ(y_l−y_i)/(λ_l−λ_i) has simple zero, while different-group active D and all extra differences stay nonzero. Thus δ R has a block diagonal leading matrix on the chosen groups; diagonals zero; offdiagonal entries inside each group, up to nonzero row and column scalars, are
 (λ_l−λ_i)/(y_l−y_i) · Σ_{u=0,a,b} v_{u,l}(α_{u,i}/α_{u,l}),
 where v_{u,l}=k_{u,l}D_{ul} at x_l=x_G, every v nonzero. All terms from explicit extra-source coefficient shifts vanish in this leading δ; no missing rows because R has exactly t rows. We use a separate auxiliary specialization of α to show every small block determinant nonzero. In each group assign distinct colors u(l) in {0,a,b} to its two or three labels. Set α_{u(l),l}=η very small, all other α_{u,l} generic nonzero independent. Then for l≠i in same group, η times the displayed sum tends to v_{u(l),l} α_{u(l),i}: because colors assigned to different labels in group distinct, this numerator entry is one of the freely nonzero α variables. All other terms remain finite before multiplying η. The resulting leading offdiag entries (apart from known nonzero factors) are independent variables α_{u(l),i} across all directed edges within group, since row colors distinct and columns different. Size-two zero-diagonal matrix has nonzero determinant product; size-three has exactly two directed-cycle determinant terms with distinct monomials in these free offdiagonal α variables, hence determinant nonzero polynomial. Choose finite nonzero generic α entries preserving full rank in this leading δ block determinant; because different groups use different columns they can even be assigned separately, and common nonempty opens also suffice.

With this fixed finite α, choose finite δ≠0 so actual x_i globally distinct and R full rank, by its nonzero leading determinant. No claim of rank at coincident x_i: this specialization only evaluates δ-scaled residual coefficient. All required k and D nonzero remain. Then choose finite ε'≠0 small in actual b_0 perturbation: rank of the exact 3t system increases from 2t to 3t because its derivative on exact kernel→cokernel is full t×t. This is ordinary Schur elimination. Hence augmented nt square injective as desired. Every b change is an actual extra relation-row entry allowed in the projected split, not a fictitious matrix deformation.

## 5. Return to actual projected tangent

These x,λ,α,b choices make full augmented coefficient at coalesced pure extras nonsingular. Choose actual physical concurrent lines with scalar hyperplane normalization, realize their velocities as in prior source, and move each extra binary point to a finite nearby pure point with distinct scalar. The expression for ζ-scaled θ columns and regular τ columns is regular at the auxiliary coalesced-extra limit, so its determinant nonzero remains. Then choose finite ζ≠0 to make all ordinary/mixed lines pairwise skew, exact initial split kernel/cokernel valid; actual first-order repair matrix invertible by the demonstrated leading determinant. Finally choose finite actual X motion parameter ε, whose induced kernel-cokernel matrix is this invertible repair, to get full perfect projected tangent rank. With genuine last marks nonzero and independent pure mark span, product-rule quotient identity proves full h q0 weighted conormal square. For odd h≥5 and t=h−2 this solves the remaining scalar exception. If h=3,t=1 use prior residue3 instead. All concentrated full residues now have symbolic proofs; partial relation widths e<h and actual adjacent critical all d at general concentrated gate still require separate work. Physical pooled chart supply and arbitrary h-tail extension already proven, and apply to these full squares.
