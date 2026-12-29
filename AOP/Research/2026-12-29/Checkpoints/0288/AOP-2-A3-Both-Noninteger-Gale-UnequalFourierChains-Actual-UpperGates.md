# Unequal Fourier overlap chains: exact mixed a3 upper rank by genuine W assignment and pure-diagonal completion

30 December 2026 JST. New exact sufficient upper-rank theorem beyond the equal-chain condition of `AOP-2-A3-Both-Noninteger-Gale-EqualLength-FourierOverlap-Chains-Joint-Transfer.md`. Independent review pending. Covers stated unequal chain arithmetic gates, not all mixed signs. No numerical tests or unverified generic matching.

## 1. Scope

Use exact conic Gale dimensions b,c,r,p,q,u,v with b,c≤r≤2b,2c, p=r-b, q=r-c, u=2b-r, v=2c-r. Assume p=k u+h, k≥1, 0<h<u, P=k+1, kq<v<Pq. Put Δ=v-kq∈(0,q). In this source let q=N Δ+R with N≥1, 0<R<Δ; number s=Δ-R of short chains of N blocks and R long chains of N+1 blocks. Let z=u-h be the number of short X groups, s0=2k+1 their label size, s1=2k+3 the long X group label size, and L=P+2. These satisfy r=(L-1)q+Δ. We prove actual full tangent span in EITHER arithmetic gate:
(A) z≤h(N-1).
(B) z=h(N-1)+m, 1≤m≤h, and
    m e ≤ h-m,
    e=max(0,ceil((s-N s0-s1)/s1)).
This is a true upper theorem at the literal rank r, in particular exact critical ceiling if r is that rank and gate holds. Neither a floor theorem nor an arbitrary noninteger-ratio result.

## 2. Unequal interval stack and physical rank opens

Take all r distinct roots of unity t_i. Arrange the X groups in consecutive arcs of this cyclic ordered physical list, adjacent pivot pairs within groups and free at an end. Additional consecutive grouping requirement for gate B below. All physical labels assigned once; no requirement Δ≥group size because we do not partition by common residues. True disjoint-group X chart as in earlier sources. P distinct poles ζ_j off these nodes, conic Q values sum of reciprocals.

Order Δ chains ν, with lengths n_ν=N (s chains) or N+1 (R chains). Let start e_ν be the cumulative sum of previous durations D_ν=(L-1)n_ν+1. The durations sum to (L-1)q+Δ=r. Set Y columns t_i^{e_ν+(L-1)l} for l=0,...,n_ν-1. As in the equal-chain source, the Y rational-evaluation stack after multiplying common Z(t)=∏(t-ζ_j) and row basis change consists of consecutive moment intervals of length L within each chain, one overlap last/first of consecutive blocks, no other overlap, and covers every degree 0,...,r-1. Thus B_full rank r, B_* on V injective and Vimage characterized by the literal duplicate-moment equality conditions. [Y,DY] full rank by distinct first two monomial exponents across all intervals; primal B columns nonzero because no single coordinate vector is supported on the q selected Fourier powers. W quotient is the overlap residual, one coordinate per chain edge (n_ν-1 each). All actual t and ζ common.

Define ω_β(d)=Σ_j β_j ζ_j^d/Z'(ζ_j), Λ_s=ω_{ℓ_s}(L-1)/ω_{ℓ_s}(0) for each short X group's kernel line ℓ_s of F_s. Retain the pole-open conditions from the equal-chain proof:
- all short/long F rows have full row rank by private pole minors; all ω numerator/denominators used nonzero;
- the Λ_s are pairwise distinct, by the consecutive-arc adjacent-pivot proof (Möbius real transformation, disjoint interval Cauchy² evaluation via Wronskians/Rolle, then source-private-pole and last-pole collision). This proof did not use uniform chain lengths;
- the actual pair coefficients allowing arbitrary pole vector β, and the pure β=ℓ_s diagonal coefficients, nonzero, by private source-pole limit at fixed roots.
These identical arguments use only physical root distinctness, group arcs, and P poles; they do not require the residue balancing of equal chains.

Short source L-kernel has B_*v_s=ℓ_s⊗q_s, with q_{s,ν,l}=Λ_s^l a_{s,ν}. Its coordinate vector is
    v_s(i)=Σ_ν α_{s,n_ν}(t_i) a_{s,ν} t_i^{-e_ν},
where α_{s,j}(t)=Z(t) H_{s,j}(t^{-1})/r and H_{s,j}(x) is the retained-moment polynomial from the equal-chain proof with j blocks:
    H_{s,j}(x)= Σ_{l=0}^{j-1} Λ_s^l x^{(L-1)l} Σ_{d=0}^{L-1} ω_{ℓ_s}(d)x^d
                - Σ_{l=1}^{j-1} Λ_s^l ω_{ℓ_s}(0)x^{(L-1)l}.
This retains the previous last moment at each overlap and discards the later first. It is an exact Fourier inverse on all r physical nodes, no factorization into common residue classes asserted. Every α_{s,N}(t_i) and α_{s,N+1}(t_i) is nonzero on a common generic pole open by the identical private-source-pole degeneration in the equal-chain proof, choosing pivot avoidance separately for each tested t_i: limit is Zlim(t_i)/(r Zlim'(ζ_P)) times geometric sum of length (L-1)j+1 in ζ_P/t_i. All finitely many nonzero rational functions meet their opens. The actual short combined kernel further requires the literal v_s|I_s=0; we make NO dimension claim for it at this fixed Fourier choice, and will prove injectivity of the transfer on this entire actual kernel. Long combined injective (F_h invertible, B_* injective), combined cokernel W⊕C^{I_h}. A legal extension J retains first duplicate moments and Fourier inverts, as before.

For any actual source-target pole vector β choice, the W response in chain ν is
    η_s(β) a_{s,ν} (1,Λ_s,...,Λ_s^{n_ν-2}),
    η_s(β)=ω_β(L-1)-Λ_s ω_β(0).
This exact formula holds also when n_ν=1, then the vector is empty. The scalar η_s can be arbitrary; generic ζ_j powers not all equal, hence nonzero functional. Pure direction β=ℓ_s gives W zero and literal diagonal response invertible diagonal scaled v_s|I_h, as before. For arbitrary β, diagonal response is the linked actual projection: each retained-moment coefficient has the above form with ω_β in place of ω_{ℓ_s} but the SAME Λ_s^l, and raw diagonal derivative is proportional to v_s(i). Therefore on any subspace where a_{s,ν}=κ_s a_ν for all short chains and zero for all long chains, every diagonal response from this source is a scalar depending on i times the COMMON function
    R0(t_i)=Σ_{ν short} a_ν t_i^{-e_ν}.
No assumption that these diagonal coefficients independent, and no equal-duration Fourier-residue assertion.

## 3. Gate A: injective W transfer alone

Assign each of the z short X source groups to one long X target group, at most N-1 sources per target (possible by z≤h(N-1)). Choose β with η_s=1 for every assigned pair and zero for all unassigned pairs. Each chain's W output at a target is a Vandermonde matrix with rows degrees 0,...,n_ν-2 and columns the distinct Λ_s of its assigned sources. Because n_ν-1≥N-1, the selected columns independent. Thus vanishing of all W outputs forces all a_{s,ν}=0, even before the source diagonal restrictions. The true transfer on the entire combined baseline kernel is injective. Ordinary Schur complement of the actual baseline then yields injective M and actual full tangent span by conic criterion. No ceiling rank overshoot assertion: this proves full at the given r.

## 4. Gate B: exact W residual plus enough consecutive diagonal evaluations

Allocate N distinct short X source groups to each of m long targets called LARGE, and N-1 to each of the other h-m SMALL long targets. This uses exactly h(N-1)+m=z distinct sources. Again η=1 for its assigned pair, zero elsewhere. For W outputs vanishing:
- Every SMALL target's assigned sources have all chain vars zero because at least N-1 W rows on every chain, Vandermonde injective.
- At a LARGE target, its N source variables on each LONG chain (N+1 blocks) vanish by the invertible N×N W Vandermonde. On each SHORT chain (N blocks), its N source variables lie in the SAME fixed one-dimensional kernel κ of the (N-1)×N Vandermonde (because the Λ_s and chosen η=1 do not vary across chains). All entries κ_s nonzero since all maximal Vandermonde minors nonzero. This also covers N=1 (empty rows and one kernel coordinate). Thus the residual variables of this large target are one scalar a_ν per short chain, with a_{s,ν}=κ_s a_ν for its N sources and zero on long chains. Distinct large targets' residual variables are independent at this stage.

For that residual group define R0(t)=Σ_{ν short} a_ν t^{-e_ν}. By §2, source actual coordinates are v_s(i)=κ_s α_{s,N}(t_i) R0(t_i), with coefficients nonzero. The true source diagonal constraints therefore already force R0 zero at all N s0 physical labels of its N source groups.

For its own LARGE target I_h, the combined diagonal derivative from the N assigned sources is some scalar at each label times R0(t_i), by the exact retained-moment extension argument in §2. Add to the assigned β for ONE of its sources an arbitrary scalar multiple of ℓ_s (pure direction). This does not change any W output, and adds to each of these target coefficients a nonzero scalar multiple of κ_s α_{s,N}(t_i) (times the previously proved nonzero pure diagonal coefficient). Thus choose that single scalar outside finitely many excluded values; all target diagonal coefficients then nonzero simultaneously. Vanishing of own target diagonal outputs gives s1 more actual zero evaluations of R0.

To provide additional zero evaluations, allocate e SMALL targets to each LARGE target, no small target shared between larges, possible by m e≤h−m. For each such small target and a designated one of the N sources of its associated large, set the extra pair coefficient to the pure β=ℓ_s direction (nonzero scale). This changes no W output. The small target's initially assigned N-1 sources have all variables zero after W equations, so its target diagonal receives exactly this one pure residual response, nonzero coefficients times the associated R0 at all its s1 labels. All other unassigned pairs zero. No interference among distinct residual groups.

We must ensure evaluation rank, not just node count. When arranging the physical roots into X groups at the start, make each of these LARGE supergroups (its own N short source groups, its own long target group, and its e allocated extra small target groups) occupy one consecutive segment of the cyclic root list. These supergroups are disjoint as sets of X groups by construction. The source groups assigned to the extra small targets belong elsewhere; their W assignment does not require physical adjacency. All other X groups can be placed consecutively in remaining segments. This is compatible with the adjacent-pair and disjoint-arc conditions for every individual group used in pole-ratio proof. Thus for each residual R0 the forced zero evaluations lie at a single consecutive segment of N s0+(e+1)s1 distinct r-th roots. Their number is ≥s by definition of e.

The s exponents e_ν of the SHORT chains are pairwise distinct modulo r. On a consecutive sequence of r-th roots t_j=t_0 ω^j, the matrix of their powers t_j^{-e_ν} is, after nonzero column scalings, the ordinary Vandermonde with distinct bases ω^{-e_ν}. Its first s rows have rank s, so the stated zeros force all a_ν zero. This is true even though the short chain starts need not have equally spaced exponents. Every residual group is killed. The actual transfer is therefore injective on the entire true baseline combined kernel; no kernel dimension guessed. All perturbation parameters chosen on actual physical free X coordinates, all pole opens common. Ordinary baseline Schur complement gives injective M for small generic nonzero perturbation, and the exact conic Gale criterion gives full tangent span. This proves gate B.

## 5. Precise remaining obstruction

For q/Δ nonintegral the W chain capacities are N-1 on short chains and N on long chains. If z<hN, the present first-order pole response cannot be onto all W long-chain rows: each chain has at most z scalar source variables and hN rows. Thus it cannot establish a combined full-row-rank (subabundant) theorem in that regime merely by adding tied diagonal channels. Gates A/B prove only injection, which is enough for the upper side. This limitation is of the particular transfer stratification, not evidence of secant defect. To close general mixed lower or wider upper, one needs genuine coupling of distinct chain variables (e.g. further perturb Y or alter interval overlap geometry), or a different physical construction. No extrapolation to arbitrary q/Δ or complete AOP.
