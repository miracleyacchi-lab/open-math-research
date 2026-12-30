# Global a3 pure extra-Q channels: private source poles and matroid rank increment preserving all literal rows

30 December 2026 JST. New structural advance for global mixed Fourier-chain transfer. Unlike bounded components, this gives arbitrarily coupled p LEFT channel matrices, while keeping ALL baseline target literal functionals exactly unchanged, in an explicit source redundancy range. The right chain maps remain structured and full combined residual rank not asserted.

## 1. Exact private SOURCE pole residue

Use the true mixed short→long extra-Q derivative of `AOP-2-A3-ExtraQpole-Actual-Mixed-Transfer-Derivative-And-Fourier-CrossCoupling.md`. Let P=k+1,L=P+2, fixed physical r-th roots with each X group on consecutive arc, adjacent pivot pairs; short source s has k pairs, free s0, long target H has P pairs, free f0. Baseline P poles ζ_j generic, all earlier fixed-root rank opens. Pure direction β=ℓ_s=ker F_s gives actual W baseline zero. Derivative pole vector
    J_Hs(z)=F_H^{-1}(A_Hs(z)−A_H(z))−D_Hs A_s(z),
    M_Hs=F_H^{-1} C_Hs, M_Hs−I=D_Hs F_s,
where C_Hs columns A_Hs(ζ_j), F_s/H own actual pole stacks. H-weighted response
    H_Hs(z)=Σ_j J_Hs,j(z)(ζ_j^{L−1}−z^{L−1})/Z'(ζ_j), Z(t)=∏(t−ζ_j).
Earlier proof established nonzero simple poles at target pivots. We show each SOURCE pivot x also gives nonzero simple pole generically, despite the D term.

At source pair a with adjacent roots x,y, A_Hs and A_H regular at x (only target pivots and source free possible), A_s has genuine simple pole only row a (P_a(s0) nonzero), so J residue is nonzero scalar times −D_Hs e_a. It remains to show
    Σ_j (D_Hs e_a)_j (ζ_j^{L−1}−x^{L−1})/Z'(ζ_j) ≠0
as rational function of common baseline ζ with physical nodes fixed.

Bring first k baseline poles near distinct private pivots of source pairs, specifically choose other pivot y_a=y for pair a, with unequal fixed nonzero small-distance slopes, retaining last ζ_P generic off nodes. Row-scaled F_s tends diagonal in first k columns, last column bounded, normalized kernel ℓ_s→e_P. F_H remains invertible at this specialization for generic ζ_P: its first k columns at source private pivots are independent because choose any k of its disjoint adjacent target pairs and use exact Cauchy² interval-average Chebyshev determinant proof of previous equal-chain source §3 (cut circle outside disjoint arcs, Möbius to real, leading Wronskians of (t−z_j)^−2 nonzero, Rolle on disjoint intervals). Its last column as ζ_P varies can complete their span because the P target pair rational functions have distinct private target poles, are linearly independent. Thus fixed generic ζ_P gives invertible F_H limit. This validates using its inverse in the limit, no independent pole changes in actual setup.

Pure matching C_Hs ℓ_s=F_H ℓ_s row by row determines true cross scalar ξ_{H,a'} for each target pair a'. Let its target pivot product P_{a'}(t). Since ℓ_s→e_P, ratio
    ξ_{H,a'} P_{a'}(s0)/P_{a'}(f0)
      → (s0−ζ_P)/(f0−ζ_P) = c*
independent of target pair a'. This is obtained by dividing the two nonzero last-column values (same target pivots), exactly legal actual ξ choice. Hence C_Hs tends F_H times diagonal d_j with
    d_j=c* (f0−ζ_j^lim)/(s0−ζ_j^lim),
    d_P=1 and d_j−1≠0 for j≤k (f0≠s0, ζ_j^lim≠ζ_P).
Consequently M_Hs−I→diag(d_j−1). The right inverse of F_s using first k pivot columns has a-th column leading nonzero ε multiple e_a (row-scaled diagonal limit; other first-coordinate entries o(ε), last coordinate 0). Since D_Hs=(M_Hs−I) applied to this right inverse (factor identity exact), D_Hs e_a has leading nonzero ε multiple (d_a−1)e_a. Weighted sum above has leading nonzero coefficient including (y^{L−1}−x^{L−1})/Z_lim'(y), since physical x,y adjacent r-th roots and 0<L−1<r. Thus nonzero on a pole open. By finite intersections retain all desired source/target residue opens at common actual poles. Each source H_Hs(z) genuinely has a private source pivot pole, including when P=2 (k=1).

In unequal Fourier setup, multiply by genuine short-chain retained polynomial H_{s,N}(z^{-1}), nonzero at every physical node by prior private-source-pole α_s nonzero proof; x≠0. Then the rational functions
    g_{H,s}(z)=H_Hs(z) H_{s,N}(z^{-1})
have nonzero private source pivot poles: for any DIFFERENT source s' its function regular at that pivot (its own source + target groups disjoint), so functions g_{H,s} (fixed target H, all distinct sources) are linearly independent. This excludes the universal scalar factors Z(z)/(1−z^r), powers z^-1 etc which are common nonzero at generic extra poles and can be absorbed into left coefficients. No physical-node singular limits used in final channel choices below.

## 2. Actual pure β freedom and literal coefficient matrices

Use global short-kernel/last moment lemma `AOP-2-A3-GlobalFourierShortKernel-ActualGrassmannLastMomentDominance.md` with z=h(N−1)+m,1≤m≤h, generic K_A plane dim m from actual η (W map), L_A generic injection as there. Choose basis of K_A, let ℓ'_s∈(C^m)^* be its coordinate row for actual source s (distinguish ℓ_s original P-dimensional pole kernel). These ℓ'_s rows may be generic together up to common GL(m), by prior Grassmann dominance. Source short chain vars (a_{s,mu}=ell'_s R_mu) (one m-vector R per short chain). Physical v_s(i)=α_{s,N}(t_i) Σ_μ (ell'_s R_mu) t_i^{-e_μ}.

For fixed target H, vary pure pair additions B_{H,s} ℓ_s to actual β_Hs, keeping their ordinary W scalar η_Hs fixed (η_Hs(ℓ_s)=0). Each B_Hs is independent free scalar on actual X-pair chart. From prior exact pure-diagonal response, at physical target label i∈I_H the baseline literal change due to source s is B_Hs times nonzero coefficient c_{H,s}(i) times Σ_μ(ell'_s R_mu)t_i^{-e_μ}; c includes α and actual pure diagonal coefficient, depends on fixed physical nodes and common baseline poles, NOT on K_A or ordinary η. Put c_{H,s}∈C^{s1}, s1=2k+3 (target group label count). Thus if
    Σ_s B_Hs c_{H,s}⊗ℓ'_s = 0,
ALL pure additions leave ALL baseline target literal row maps unchanged on the entire W-kernel (not just actual literal-free subset). Source combined equations unchanged. Different target rows B_Hs independent. No need to zero each pair alone; actual tensor coefficient identity exact.

Choose p extra distinct poles ξ_1,...,ξ_p off all physical/baseline poles, with arbitrary common perturbation weights nonzero (absorb weights into channels). By §1, for each target H and every subset S of sources, the scalar rational function map on ker[c_{H,s}:s∈S] sending coefficients u↦Σ_{s∈S} u_s g_{H,s}(z) is injective. Its dimension is |S|−r_c(S). Evaluation at p generic distinct extra poles has rank min(p,|S|−r_c(S)): elementary greedy pick independent evaluations of a finite-dimensional rational function space, avoiding finitely many poles/nodes/previous points, since nonzero rational fn has finite zeros. This yields a nonempty rank-open in p pole variables for every H,S; finite intersection gives one common extra pole tuple. Thus augmented column family
    c~_{H,s}=(c_{H,s}, g_{H,s}(ξ_1),...,g_{H,s}(ξ_p))∈C^{s1+p}
has vector matroid rank on every subset S exactly
    r_aug(S)=min(|S|, r_c(S)+p).

## 3. Exact matroid partition rank increment (preserving literal)

Assume source redundancy z≥m(s1+p). For one target H compare column tensors c_s⊗ℓ'_s and c~_s⊗ℓ'_s with generic ℓ'_s∈(C^m)^* (common coordinate basis, rank m). Generic rank of such a family v_s⊗generic ℓ'_s is the m-fold union rank of the vector matroid of the fixed v_s. Indeed a subset can be independent iff it partitions into m groups each v_s independent. Forward from determinant minor expansion by assignments of each column to one of m row blocks: any nonzero term requires each block's v_s subdet nonzero. Reverse by setting ℓ'_s to the coordinate basis vector corresponding to its assigned block and using independent block columns. Hence generic rank is this matroid union rank, whose standard Edmonds matroid union min-max formula is
    R_m(v)=min_{S⊂[z]} (z−|S|+m r_v(S)).
(Ordinary vector field C; this is the classical exact matroid union theorem.) Generic kernels/bases realize all such simultaneous nonzero determinant conditions by prior actual Grassmann dominance; no independence between η and source coefficient rows beyond that.

For any S with |S|≥r_c(S)+p, augmented expression = z−|S|+m r_c(S)+mp ≥ R_m(c)+mp. For |S|<r_c(S)+p, augmented expression = z+(m−1)|S| ≥ z ≥ m(s1+p) ≥ R_m(c)+mp (since r_c≤s1). Thus R_m(c~)≥R_m(c)+mp. Opposite inequality by adding mp rows, so exact rank increment mp. Consequently on kernel of literal map B↦Σ_s B_s c_s⊗ℓ'_s the augmented p-channel map
    B ↦ (Σ_s B_s g_{H,s}(ξ_l) ℓ'_s)_{l=1}^p
is surjective onto all p copies of (C^m)^*. This does NOT assume original literal coefficient rank m s1; argument holds with all its actual dependencies. For every target finitely many rank opens intersect common generic K_A and extra poles. Hence genuine β additions with exactly zero baseline literal effect can prescribe these p left row forms independently at each target.

## 4. Project to actual long W cokernel and remaining right map

Previous global lemma identifies long W cokernel C_A dimension h−m as C^h/L_A(K_A), with exact projection after eliminating lower N−1 edges. At each pole ξ the long W edge direction E_H(ξ) supported at target H with entries (1,ξ^{L−1},...,ξ^{(L−1)(N−1)}). Map C^h→C_A sending e_H to its class is generically onto: after scaling by ξ^{−(L−1)(N−1)}, as ξ→∞ it limits the last-row coordinate map, which is exactly quotient C^h→C^h/L_A(K_A) and onto. Nonzero minor rational in ξ. Thus further common extra-pole rank opens ensure onto at each ξ_l. For each l, arbitrary target left row forms from §3 then induce ANY linear map A_l:C^m→C_A, jointly independently over p poles.

Actual unequal chain formula gives right short→long coefficient matrix R_ξ of size R×s (R=#long chains, s=#short chains; earlier variables), entries
    (R_ξ)_{long ν, short μ}=ξ^{e_ν−e_μ+ε_{ν,μ} r},
with ε=1 if short interval μ follows long ν in chosen linear order, else0. Common scalar ξ^-1 Z(ξ)/(1−ξ^r) and extra Q weight nonzero generic absorbed in A_l. This follows exact geometric row dependence on long-chain edge index in prior extra-Q derivative source. Therefore the pure perturbation derivative into the ACTUAL missing-W cokernel on the residual W-kernel variables R_μ is precisely
    Σ_{l=1}^p A_l⊗R_{ξ_l} : C^m⊗C^s → C_A⊗C^R,
with A_l independently arbitrary, R fixed true structured matrices. Baseline source/target literal maps exactly unchanged by our chosen pure additions (because §3 kernel), so on actual literal-diagonal-free residual, this is a legitimate induced derivative (standard nested Schur applies once baseline rank properties established). No private target localization requiring all v_s(x)=0 and no collateral discarded: poles remain generic away from all nodes, arbitrary common pole values with actual shared β accounted exactly by joint matroid increment. Ordinary β background derivative can be handled by adding scaled pure additions, as prior component proof, since baseline W and literal maps preserved.

Remaining: establish full maximum rank for the structured right matrices R_ξ and actual baseline literal restricted domain; generic full left maps alone insufficient. Also the redundancy z≥m(s1+p) is genuine and may fail other central regions. No new complete a3 rank interval or mixed-sign closure asserted from this lemma.