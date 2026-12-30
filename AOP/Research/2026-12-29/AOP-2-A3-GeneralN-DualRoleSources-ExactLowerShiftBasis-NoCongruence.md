# General N≥2 dual-role lower-shift realization: exact actual η at perturbed block lines

30 December 2026 JST. This addendum removes N=2 restriction from `AOP-2-A3-N2-DualRoleSources-ActualJointLiteralChannelBudget.md`. It retains all the dual-role source budget, actual right-channel options, full target rank, physical bin allocation, and final signed Schur proof. It replaces that theorem's special K_A realization (§4) by the following exact arbitrary-N lower-shift lemma plus a two-scale coordinate choice. No congruence condition on support sizes, no independently assumed η chart at special K.

## 1. Exact lower-shift basis for arbitrary disjoint-support lines

Let N>=2,d=N−1. The source coordinate count is z=h d+m, as in the true global Fourier short-kernel setting. Let D_Λ=diag(Λ_s) with all z distinct (actual pole-open). Take an m-plane K spanned by m disjoint-support lines, partitioning all z source indices into groups I_i of sizes n_i>=N, and with nonzero entries of the line vector k_i at every coordinate in its group. No assumption n_i≡1 mod d.

We construct EXACTLY h row vectors η_H such that
    η_H D_Λ^q annihilates K for all 0<=q<d,
and these h d rows form a basis of K^⊥. The further independence of D_Λ^0K,...,D_Λ^d K follows immediately within each group from n_i>=d+1 distinct Λ and nonzero line entries: any polynomial relation degree<=d has at least d+1 roots. This includes the lower shifts and one further last shift.

For each support group choose one anchor coordinate. Partition its other n_i−1 coordinates into full blocks of d and a remainder of <d. For every full block together with the same anchor (d+1 coordinates), choose a nonzero row η supported on it satisfying exactly d equations
    Σ_s η_s Λ_s^q (k_i)_s=0,   q=0,...,d−1.
The d-by-(d+1) scalar weighted Vandermonde has full row and its kernel line has ALL entries nonzero (every maximal minor nonzero). Thus such η exists. Its d shifts η D_Λ^q are independent on the d PRIVATE coordinates of this block by weighted square Vandermonde. They annihilate K. Full-block shift spans across different blocks/groups are independent: their private coordinate restrictions are invertible and disjoint, and a vector supported only on anchors annihilating K is zero. Their total span is exactly the subspace of K^⊥ supported on all covered coordinates (anchors + their full blocks), since this subspace has one condition per group and dimension the sum of private covered counts.

Because n_i>=d+1, every group has at least one full block and hence >=d covered coordinates. The quotient of K^⊥ by the full-block span is identified with its REMAINING coordinate values (remainders in each group): arbitrary such values extend to K^⊥ by the anchor condition, kernel is exactly the covered-coordinate subspace. Total number of remaining coords is divisible by d, since z−m=h d and covered private counts divisible by d.

Partition all remaining coordinates, across all groups, into global d-blocks. For each global d-block, construct one row η as follows. Within each group, set its chosen remaining coordinate values for this block to arbitrary nonzero values, all its other remaining coords to zero. Use d already-covered distinct coordinates of that group to solve the d equations of annihilating D_Λ^q k_i q=0,...,d−1. The square weighted Vandermonde on these covered coords invertible (nonzero k_i entries); other covered values can be zero. Sum the local pieces across groups. This η annihilates all lower shifts of K. In the quotient by covered-coordinate span its d shifts have exactly the nonzero values on the chosen global d-block of distinct Λ coordinates, forming invertible weighted d-square Vandermonde. Different global blocks have independent quotient spans. Hence all local full-block and global residual-block shift rows form a basis of K^⊥, exactly h generating η rows with d shifts each.

This is an actual η choice: in the inherited mixed physical cross-transfer, for each source-target pair the ordinary scalar η_{Hs} can be independently prescribed, because its true β linear functional is nonzero (k>=1). No fictitious independent shift rows used; they are shifts of the constructed h rows themselves.

## 2. Transport to the true dual-role K and choose last map

In the dual-role source theorem, choose group size
    p'=max(P_ch,N), M=max(D+1,ℓ1+P_ch,N)
instead of max with 2. Each earlier active group has p' sources, last active and each inactive dedicated group M. Extra sources may be unassigned to active roles; their inactive bin or arbitrary pure coordinate assignment is as before. All m coordinate supports at the following block specialization have size>=N. W-injective orientation can simply use m pure coordinate groups of size>=p' and the above construction.

For W-row orientation with t>0, assign the coordinate rows
    ℓ'_s = ε e_{bin(s)} + δ e_i   for source assigned active group i,
    ℓ'_s = e_{bin(s)}             for dedicated/unassigned source.
At ε=0 and any δ≠0 this is precisely an m-plane of disjoint-support lines with nonzero entries throughout each support; dedicated groups give the inactive supports. If t=0 use pure active groups directly, no ε. Scaling ALL active basis columns by δ is just an invertible choice of basis for every δ≠0; the underlying plane K(ε) does not depend on δ.

At ε=0 the constructed η shifts have full lower rank and all D_Λ^0..D_Λ^d K independent. The lower-shift annihilator space for nearby ε,
    {η : η D_Λ^q K(ε)=0 for 0<=q<d},
has constant dimension, since a nonzero minor of those lower shifts persists. Transport each constructed η along a rational local nullspace chart: retain free coordinates, solve selected pivot coordinates of the annihilation equations. Their actual lower W rank remains full for sufficiently small ε by its existing determinant at zero. Choose finite nonzero such ε. The final shifts D_Λ^d K(ε) remain independent of the sum of lower shifts. Therefore in this EXACT allowable affine η-row space, restrictions η_H D_Λ^d|K(ε) are independently arbitrary forms on K(ε) (linear extension off the lower-shift span). The lower full-row condition is a nonempty open by the transported witness. Intersect with the open that the last moment map L_A into C^h is injective (m<=h), available by that surjectivity. Thus actual A_- full row rank, exact kernel K(ε), A_+ full column, and actual W-only coker dimension h−m, as required. This is the same exact last-map/quotient proof as the generic global W lemma, now justified at the special dual-role plane.

Fix ε≠0 and this actual allowable η. We can make δ/ε as small as desired without changing K or its actual η, because δ merely rescales the active basis columns. Source literal equations from active-role groups, after dividing their nonzero coefficients by ε, have form e_bin+(δ/ε)e_active and hence tend to the ideal inactive bin evaluation. Dedicated/unassigned rows are already pure. The t=0 column-only case ignores source literal rows. Actual E(ξ) coker surjectivity still holds on a common generic pole open by prior infinity-last-moment proof with this exact A_- and A_+.

## 3. Joint literal/channel solve and all other proof steps unchanged

Use the exact coefficient rank and physical bin/reserve construction from the N2 dual-role theorem, with the N-aware p',M above. For active group i its v,c aggregate on active coordinate is δ Σ B_s(v,c), while its unwanted inactive aggregate has coefficient ε. Dedicated groups have only inactive rows with coefficient 1, so solve exactly to cancel these sums and realize independently all needed inactive W and literal arrays. This is the same actual block solve: earlier active groups set their desired W vectors, last active group also controls full target literal array, dedicated groups cancel all inactive contamination and prescribe inactive W/literal arrays. Arbitrary fixed background on earlier active literal coords is dominated by controlled target scaling, and source literal limiting rank follows by δ/ε→0. No independent target form assumption beyond the proved actual scalar c,v group ranks.

Choose abstract nonzero right+ideal literal rank witness as before (uniform convolution or three-pole normalized tall pencil). The actual special plane η has now been justified. With finite small δ/ε, desired coefficient arrays in generic true poles and actual E coker lifts, exact direct B solve, controlled target scaling, then global pure-B scaling to dominate ordinary literal/Q derivative background, every step of the prior actual joint stack proof applies unchanged. In particular we again count ALL literal rows in row-full orientation and fill all remaining columns in column orientation; genuine nested Q/free-X/conic Gale Schur yields actual tangent rank.

Thus the theorem `AOP-2-A3-N2-DualRoleSources-ActualJointLiteralChannelBudget.md` holds with ANY N>=2, P'=max(P_ch,N), M=max(D+1,ℓ1+P_ch,N), with the same exact group count z>=P'(m_A−1)+M(t+1) (or z>=mP' in W-injective), label/bin/dedicated budgets and right-method gates. No support-size congruence or larger pole count needed. N=1 source scarcity remains unresolved.

## 4. Actual eventual open-stratum consequence

Use the same exact slope ledger with fixed x∈(1,2), κ=k+α, N=floor(1/α), β=1/α−N, k0=floor(1/β−1), γ=1/β−(k0+1), excluding integer/reciprocal seams. z/m→(N−1)/β+1, all degree/target label/bin budgets eventually on a compact open interval once strict source count margin against P' holds (t bounded, S linear, M fixed). For three-pole method when β<1/2 and N>=2,
    (N−1)/β+1 > max(k0+2,N)=P'
because for N=2 the difference from k0+2 is γ>0 and β<1/2, and for larger N it only increases. This covers every such lower-half reciprocal open stratum, independent of k. With k0=0 (β>1/2), original p=min(R,ceil(R/S)+1) asymptotically ceil(β/(1−β))+1; strict source margin is
    (N−1)/β+1 > max(p,N).
The N side is automatic for N>=2; remaining strict condition (N−1)/β>ceil(β/(1−β)). Sufficient β<(N−1)/N, plus actual p<=D0 (automatic on these strict compact intervals since N and p bounded accordingly). Thus N>=3 gains a broad upper-half interval as well. These are true eventual all-critical rank intervals under the exact preceding proof; no seam/finite-width or all-a3 claim.
