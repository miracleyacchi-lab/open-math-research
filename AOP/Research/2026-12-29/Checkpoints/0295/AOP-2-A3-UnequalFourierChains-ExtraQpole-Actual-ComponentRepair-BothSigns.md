# Unequal Fourier chains: extra-Q-pole exact component repair, both signs without spare-channel bound

30 December 2026 JST. New proposed mathematical theorem, independent review pending. Uses the exact a3 conic Gale criterion and earlier actual mixed transfer, plus the extra-Q-pole derivative of `AOP-2-A3-ExtraQpole-Actual-Mixed-Transfer-Derivative-And-Fourier-CrossCoupling.md`. Proves true expected rank for a broader unequal-chain arithmetic gate; includes k=1,N=1 and arbitrary component sizes. No finite rank scans. Not all a3.

## 1. Scope and component baseline

Use exact Gale dimensions b,c,r,p,q,u,v, b,c≤r≤2b,2c, p=r-b, q=r-c, u=2b-r, v=2c-r. Assume
    p=k u+h, k≥1, 0<h<u, P=k+1,
    kq<v<Pq, Δ=v-kq,
    q=NΔ+R, N≥1, 0<R<Δ, s=Δ-R,
    z=u-h=h(N-1)+m, 1≤m≤h.
There are s short N-block chains and R long N+1-block chains, z short X source groups and h long X target groups. Let s0=2k+1,s1=2k+3,L=P+2,D0=(L-1)N+1, so r=D0 Δ+(L-1)R. Partition h targets into m components l_j≥1 summing h, and z sources into them with n_j=l_j(N-1)+1, total n_j=z. Set
    D_j=n_j s0+l_j s1,
    d_j=s-D_j,
    c_j=(l_j-1)R.
Require D_j≤s for every component and all d_j-c_j of the same weak sign. NO bound on l_j or k,N beyond the displayed. Then literal true expected tangent rank at r follows. Same-sign component arithmetic still required; mixed signs not addressed here.

Use the true fixed-root unequal Fourier intervals, physical adjacent-pair groups and actual X/Y charts of earlier sources. Arrange each component's entire set of physical X groups in one consecutive segment of the circular r-th root list. Separately arrange the Fourier chain order as R long chains, each followed by one segment of consecutive short chains; the segment counts s_ℓ differ by at most1 and sum s, so some segments can be empty. Within short segment ℓ, each chain's duration is D0 and starts are e_{ℓ,0}+D0 a, a=0,...,s_ℓ-1. These chain orders are independent of the physical label grouping. The overlap stack rank, nonzero α_{s,N}(t_i) for every source/physical label, distinct source Λ_s, and genuine pole-vector/diagonal channel opens follow exactly as in the approved unequal Fourier source. Also Λ_s≠x^{L-1} for each selected physical target pivot x: each is a nonempty rational open by private-source-pole limit Λ_s→ζ_P^{L-1} with ζ_P free, then intersect.

For each component choose generic within-component W coefficients η_hs (zero across components), same on all chains. As in approved second-scale source, short W matrix has n_j-1 rows and n_j columns, full row and kernel line κ all entries nonzero (each n_j-1-square minor witnessed by assigning N-1 sources per target). Long W matrix full col (capacity N per target). For a true residual on W-kernel, only short chain vars remain:
    a_{s,μ}=κ_s a_{j,μ},    R_j(t)=Σ_{μ short} a_{j,μ} t^{-e_μ},
and actual v_s(i)=κ_s α_{s,N}(t_i) R_j(t_i). Source diag forces zero at all n_j s0 source labels. Choose pure β directions within component added to assigned η choices to ensure each target diagonal coefficient on R_j(t_i) nonzero, since genuine pure coefficient nonzero. Then all D_j component label eval rows on W-kernel independent by consecutive-root Vandermonde and D_j≤s. Thus the actual baseline transfer residual K_j consists exactly of R_j vanishing at all D_j physical component labels, dim d_j=s-D_j. Cokernel only l_j-1 missing W dimensions per long chain, total c_j=(l_j-1)R. Source own diagonal row restriction is legitimate as in earlier proof (onto even before target rows; augmented rank equivalence). Source actual short-kernel and target long-quotient ranks locally constant for subsequent Q perturb: L-kernel Δ and literal s0 diagonal rows full (restrict to short chain variables; Δ≥s≥D_j), and long L injective. This permits ordinary lifts.

## 2. Convenient actual W cokernel bases at selected target pivots

For each component choose one omitted target h0, and at every other target h select a single pivot x_h (any fixed pivot). There are a=l_j-1 selected targets. Let E_h(x) be the vector in long-chain W row space supported on target h with entries (1,x^{L-1},...,x^{(L-1)(N-1)}). The classes of the a vectors E_h(x_h) give a basis of the long-chain W cokernel on a common generic η open.

Proof: specialize the within-component W coefficients to allocate N sources to target h0 and N-1 sources to each other target. These counts sum n_j. Long W map full column by Vandermonde. Cokernel splits into one dimension at each target h≠h0. There, E_h(x_h) has nonzero class because adding its distinct parameter x_h^{L-1} to the N-1 assigned Λ_s gives a square Vandermonde full determinant (N=1 means no assigned sources at these targets and E_h=1). Thus the a selected vectors span cokernel in this specialization. This property is a nonempty rank open in generic η and common poles; intersect with full short W row rank and κ all nonzero, etc. We do NOT use the specialized allocation's possibly zero κ entries as the actual baseline. The long-chain W matrices are identical for every long chain, so the cokernel basis here applies to each.

## 3. Pure pair Q-derivative and PRIVATE target-pivot localization

Add to the genuine X transfer pair pole choices one scalar multiple τ of special pure β=ℓ_s for a designated source s in the same component as each selected target h. These are actual source-target free X perturbation coefficients. (Other pure additions needed for nonzero baseline diag can already be fixed.) They change no W baseline outputs. On W-kernel every diagonal at target h is still scalar×R_j(t_i), and all coefficients remain nonzero for generic τ; source unchanged. Thus baseline K_j and W-only cokernel projections fixed for generic τ. We will show the derivative contributed by THESE designated pure pair directions is itself maximal; other assigned β derivatives are legitimate background.

Use the actual extra-Q-pole derivative source: new pole z_* in physical Q-values perturbs the W response of this pure pair, after normalization and subtraction of actual target L-image, by
    T0(J_hs(z_*)⊗B_{z_*}v_s).
Here
    J_hs(z_*)=F_h^{-1}(A_hs(z_*)-A_h(z_*))-D_hs A_s(z_*),
and dependence on unknown source lift eliminated via M_hs-I=D_hs F_s and the differentiated source L equation. Its scalar long-chain response factor
    H_hs(z_*)=ω_{J_hs(z_*)}(L-1)-z_*^{L-1}ω_{J_hs(z_*)}(0)
has a genuine simple pole at EVERY target pivot x on the common generic baseline pole open (for each x use the previously proven private target-pole nonzero weighted residue). This property holds simultaneously by finite opens; select x_h as in §2. Other designated pair targets in same component have J regular at x_h, since x_h belongs to their neither source nor target group.

Take extra pole z_*→selected x_h, weight its Q variation by (z_*-x_h). On a true residual vector of this component, R_j vanishes at every component label including x_h. Thus v_s(x_h)=0 for ALL its sources, and B_{z_*} v_s analytic at x_h. Consequently the weighted extra-pole response for any OTHER target of this same component tends zero (its J regular and B analytic). The response for target h has the nonzero simple-pole residue H_hs at x_h. This proves PRIVATE TARGET localization on this actual residual, not by ignoring collateral terms.

Compute the value of B_{z_*} v_s on one long chain ℓ at its block l. The previous exact cyclic convolution formula, since all long-chain moments zero, is
    (B_{z_*}v_s)_{ℓ,l}
      = [Z(z_*) H_{s,N}(z_*^{-1})/(1-z_*^r)] z_*^{e_ℓ+(L-1)l-1} κ_s
        · Σ_{μ short} a_{j,μ} z_*^{-e_μ+ε_{ℓ,μ}r},
with ε_{ℓ,μ}=1 if short interval μ follows long ℓ in the chosen linear order, else0. Here H_{s,N} genuine retained-moment polynomial, α_{s,N}(t)=Z(t)H_{s,N}(t^{-1})/r, nonzero at x_h. At physical root x=x_h the sum numerator is R_j(x)=0, denominator is 1-x^r=0 with simple derivative -r/x. Thus its limit is exact ratio of derivatives:
    (B_x v_s)_{ℓ,l}
    = -κ_s α_{s,N}(x) x^{e_ℓ+(L-1)l}
       [R_j'(x) + (r/x) Σ_{μ after ℓ} a_{j,μ} x^{-e_μ}].
The notation B_x refers to this removable-singularity evaluation on v_s (not inversion of t_i-x at a nonzero coordinate). All prefactors κ_s,α,x^{e_ℓ} nonzero. Consequently the weighted extra pole at x_h gives, in that component's W long-chain quotient, the vector E_h(x_h) projected to coker times the nonzero scalar and the functional
    L_{x_h,ℓ}(a_j)=R_j'(x_h)+(r/x_h) Σ_{μ after ℓ} a_{j,μ} x_h^{-e_μ}.
The residue multiplier H_hs nonzero; x^{(L-1)l} is exactly E_h direction across N edge rows. Other targets of this component receive zero in this limit. Thus use one extra pole per selected target, each weighted by its vanishing distance and approaching its own selected x_h. By §2 those a target projections form an invertible change of basis in each long-chain missing-W coker, so the limiting PURE designated-pair derivative rank is exactly the rank of the aR scalar functionals L_{x_h,ℓ} on K_j. Collateral responses in OTHER components from the same extra poles need not vanish (their residual v may not vanish at x_h), but do not cross components because pair vectors are only within their actual components. For each component independently we may prove its derivative-rank polynomial nonzero using this specialization and setting other extra-pole weights zero; common aspect handled in §5. No independent extra poles per source-target matrix entry.

## 4. Exact joint functional rank via balanced short segments and confluent evaluations

For the chosen component, let a=l_j-1 selected pivots x_h. All its D_j distinct physical labels form one consecutive r-th root segment. Their D0-power inverses t_i^{-D0} are also distinct: the period is r/gcd(r,D0) ≥ r/D0 > Δ ≥ s ≥ D_j. (r=D0Δ+(L-1)R, strict R>0.) In particular the a selected x_h^{-D0} are distinct and no unselected label has one of these powers.

For each selected x, K_j already satisfies R_j(x)=0. The first long chain precedes every short segment by chosen ordering, so the functional L_{x,0} equals R_j'(x). Subtract consecutive long-chain rows: their difference gives (r/x) times the sum in the short segment between them (nonzero multiplier). The last segment sum follows from R_j(x)=0. Hence simultaneous vanishing of all R long-chain functionals at x is EQUIVALENT to
    R_j'(x)=0,
    every segment's polynomial sum R_{j,ℓ}(x)=0.
For R=1 this says derivative zero and its one segment sum already zero, consistent.

Each segment polynomial has the form
    R_{j,ℓ}(t)=t^{-e_{ℓ,0}} F_{j,ℓ}(t^{-D0}),   deg F_{j,ℓ}<s_ℓ.
Thus all its zeros at the a selected x impose exactly divisibility by
    P_sel(Y)=∏_{selected x} (Y-x^{-D0}).
If s_ℓ≤a it is identically zero. If s_ℓ≥a, its remaining free coeff count s_ℓ-a and quotient polynomial degree<s_ℓ-a. Because segment counts differ by at most1 and a integer, EITHER all s_ℓ≥a OR all s_ℓ≤a (or both if all equal a); therefore total remaining coefficient count after these segment conditions is exactly max(0,s-aR).

If all segments zero the kernel zero, matching the formula below. Otherwise their sum factors
    R_j(t)=P_sel(t^{-D0}) S_j(t),
where S_j(t) is linear combination of t^{-e_μ} for the truncated first s_ℓ-a starts within each segment (still distinct exponents mod r), total s-aR free coefficients. At unselected physical component labels t, P_sel(t^{-D0}) nonzero as proved, and original R_j(t)=0 forces S_j(t)=0. At a selected label x, the derivative condition is
    R_j'(x)= P_sel'(x^{-D0})(-D0 x^{-D0-1}) S_j(x)=0;
the scalar nonzero by distinct selected powers, so also S_j(x)=0. Hence the remaining joint constraints are EXACTLY S_j vanishing at all D_j physical component labels. Their consecutive-root evaluation Vandermonde has rank min(D_j,max(0,s-aR)) exactly. The joint kernel dimension is
    max(0,s-aR-D_j)=max(0,d_j-c_j).
Therefore all aR repair rows together have rank min(d_j,c_j) on the actual residual K_j. This proof uses the physical choice of chain segment durations and exact confluent rows, not generic unknown subspace interactions.

## 5. Common extra poles, background derivative and nested physical Schur

Choose enough extra pole parameters (h-m, one per selected target overall) with arbitrary coefficients. For each component j, the above limiting choice of poles near its selected pivots with weights their vanishing distances (others coefficients zero) proves a nonzero maximal minor of the PURE designated-pair Q derivative on that component. If a component has zero c_j this is vacuous. The minor is a rational function of the common extra poles/weights (baseline pole and actual charts fixed); nonzero limit implies actual nonempty open with distinct extra poles off all nodes and baseline poles. Different components can choose distinct pole specializations in this argument; the derivative maps are still block-diagonal across components (all pair coefficients outside component zero). A finite intersection of these nonempty opens in the one COMMON extra-pole/weight parameter space ensures each component maximal simultaneously, irrespective of collateral derivative values in other components at any one specialization. No simultaneous independent pole choices are asserted without this open-set argument. Same-sign d_j-c_j gate makes total rank Σ min(d_j,c_j)=min(Σd_j,Σc_j).

Now hold such actual Q perturbation direction fixed. Within each component pure assigned β additions multiplied by τ leave baseline K_j and W-only coker exactly fixed on the generic nonzero coefficient open. Lifts of actual short combined kernels as extra-Q parameter ε varies can be chosen rationally independent of τ (their definitions depend on grouped X,Y,Q, not pair perturb coefficient choices). In derivative of actual transfer projected onto fixed baseline missing W rows, all ordinary β terms give some actual background D0 independent of τ; the extra pure pair terms give τ times the derivative D just proved maximal, by the exact extra-pole derivative identity (unknown source derivatives eliminated). Target moving cokernel projector contributes no term to each pure pole difference because that pole difference was ZERO at baseline. The diagonal response irrelevant in projection onto the W-only coker after all baseline diag rows onto; actual tied diagonal rows were included in K_j.

Hence induced derivative D0+τD has a maximal minor with nonzero leading coefficient in τ. Choose τ generic finite, retaining baseline nonzero diagonal coefficients. Then generic nonzero ε (actual additional Q poles with these fixed weights) yields maximal true short-kernel→long-cokernel transfer by ordinary Schur complement at baseline. Holding those actual Q values fixed, the actual free-X perturbation then gives combined conic Gale M maximal by its own rank-minor Schur argument. Finally the conic augmentation produces expected original tangent rank at generic nonzero conic parameter. All are actual successive nonempty rank opens, no unrelated abstract block sum. This proves the theorem in §1, with no need for endpoint-zero spare directions (P=2 permitted) or bound on l_j or N beyond N≥1.

## 6. Limits

The same-sign component condition is still necessary in this proof: each component is repaired to its own maximal possible rank, no cross-component transfer assumed. Also the initial integer allocation z=h(N-1)+m with 1≤m≤h and D_j≤s used to ensure literal baseline source+target diagonal onto are genuine gates. This source does not claim arbitrary mixed aspect, all other floor/ceil, or AOP complete. The key new fact is exact arbitrary WITHIN-component joint rank for the actual extra-Q derivative, not just a pair channel. No finite numerical verification needed; independent mathematical audit pending.
