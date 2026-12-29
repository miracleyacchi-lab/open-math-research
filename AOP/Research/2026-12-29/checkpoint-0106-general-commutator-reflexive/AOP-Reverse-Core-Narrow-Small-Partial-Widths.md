# Direct optimal partial width at t=h+k without a quadratic-width core (small e gate)

Characteristic-zero symbolic proof, pending independent review. This uses the actual reverse-core projected tangent quotient and its scalar-pole deformation, not a generic independent-conormal assumption. It proves BOTH optimal partial widths (row-full floor and column-full ceil) at a fixed h-layer whenever t=h+k, k≥1, 2≤e<h and e(k+2)≤h. The equality case is a common perfect partial square. It is independent of the broad L(h+1) color gate; in particular can combine with the separately proved Loewner–Gale full h square at the same t and arbitrary later h-tail extension. It does NOT assert optimal partial width for e(k+2)>h.

## 1. Exact setup and count

Use the physical reverse-core construction of AOP-Reverse-Core-Optimal-Partial-All-Relation-Widths.md, §§2–3. There are two full A slices with B dimension c=h+1 and binary C; t additional projected A-pair slices. The retained coordinate dimension is 2q0 where q0=2c+t; S0=h+t+2. Relation width e means last space dimension d0=q0−e. Each full group has the same e+1 active relation rows, with r_1,...,r_e standard basis, r_0=−sum, remaining r_u=0. The total optimal active labels are K_tot=floor(e q0/h) or ceil(e q0/h). Thus the required active extra count is

 K_row=floor(e(t+2)/h)−2,
 K_col=ceil(e(t+2)/h)−2.

For t=h+k and 0<e(k+2)≤h, K_col=e−1; K_row=e−2 if strict, and K_row=e−1 if equality. Let K be the selected extra count and D=e t−hK. The residual pole rank goal after eliminating ordinary scalar-fiber h variables per extra is injectivity for the column case, or rank hK+2(h−e)=e t−s for the row case, where s is the exact floor remainder. The previously derived actual physical split and kernel/cokernel computations are valid for any extra b rows (active or not); the core rows alone ensure full relation rank and all last marks genuinely nonzero.

Choose all K active extra relation rows b^m=e_m in independent components m=1,...,K, and all other extras zero. This is compatible with the e relation width even when K<e. Let Y (c×t) have normalized columns y_j, with first coordinate1 and second a_j, all a_j distinct and nonzero; choose Y full row rank. Write A=diag(a_j). Let the scalar cluster s_j=σ+ζλ_j, with σ≠0 away from core limiting scalars. As in the actual auxiliary common-C_i limits of the earlier proof, eliminate the h fiber variables and use the normalized difference of the two extra target outputs. At leading pole, use source rescaling x_j=θ_j/a_j, which is invertible. In active target m its mth source-component map (other source components vanish) is, up to nonzero target scalar,

  [Σ_{j≠m} D_mj x_{j,m} y_j] mod span y_m,
  D_mj=(a_m−a_j)/(λ_m−λ_j).

This follows directly from the actual difference bracket: at ζ→0 it is (C_j−C_m)(C_1−C_0)/((C_m−C_1)(C_m−C_0)), and C_j−C_m=σ(a_m−a_j)/(a_m a_j). All active target denominators in this expression are nonzero. The leading pole rank is hK: for each m independently the y_j (j≠m) classes span C^c/span y_m because Y spans, every D_mj≠0, and source components m distinct. Inactive extra targets have zero pole and may be discarded.

There are 2(h−e) additional regular nonextra rows from the z_0 output at the inactive core B rows. Let G=πY, with π the quotient projection onto these h−e coordinates in the common normalized B basis x_r, r=0,...,h. At the above source rescaling the regular block in slice i is, up to a nonzero common factor,

  G D_i H_i(x),   D_i=diag(σ−C_i a_j),

where H_i is the scalar functional on e relation components explicitly derived in the previous note:

 H_i(v)=Σ_{u=1}^e v_u [1/(a_u^core C_{1−i}−σ)−1/(a_0^core C_{1−i}−σ)].

Here H_i(x) means apply that functional separately at every source label. The two H functionals have nonzero values on every coordinate and distinct ratios H_0(e_u)/H_1(e_u) for each u, by the earlier factorization at distinct core scalar coordinates a_u^core and C_0≠C_1. Choose σ,C_i and all core scalars avoiding every zero denominator and ensure each D_i invertible.

## 2. Strict row case K=e−2

There are two free source relation coordinates unused by the pole rows. On their 2D coordinate span H_0,H_1 are independent. Thus arbitrary independent label sequences H_0(x),H_1(x) can be realized by these two free coordinates and they lie in the pole kernel. Because Y is full rank, G=πY is onto C^{h−e}. Each D_i invertible, so the two regular outputs together have exact rank 2(h−e) on this free part of the pole kernel. Thus combined rank hK+2(h−e), exactly the desired row-full rank after fiber elimination. This argument needs no specialized Y beyond its full generic rank and chart conditions.

## 3. Column case and equality K=e−1: exact kernel subspaces

Write x_m∈C^t for the component sequence for active m and x_f∈C^t for the one free component f=e. Put Z an actual t×(k−1) basis of ker Y, as q0 relation count implies t−c=k−1. We will explicitly choose it with zero active rows. Pole kernel for active m is

 L_m = span E_m ⊕ diag((λ_m−λ_j)/(a_m−a_j))_{j≠m} Z,

where E_m is the coordinate vector at label m, the own diagonal in the second term may be any value since row m of Z is zero. Indeed vanishing of target quotient means the vector with off-diagonal coordinates D_mj x_{j,m} and a suitable own coordinate belongs to ker Y; this gives the second term and free own first term, and conversely. Other active rows of Z vanish as well. Thus dim L_m=k. The free sequence x_f unconstrained.

Let α_m=H_0(e_m)/H_0(e_f), β_m=H_1(e_m)/H_1(e_f), all α_m−β_m nonzero. Divide the regular outputs by their nonzero free coefficients, then set w=x_f+Σ α_m x_m and δ=Σ(β_m−α_m)x_m. Vanishing of both outputs is precisely

 D_0 w ∈ ker G,   D_1(w+δ) ∈ ker G.

If we can realize T=ker G such that all L_m, D_0^(-1)T, D_1^(-1)T are in direct sum, then δ∈D_0^(-1)T+D_1^(-1)T forces every active x_m=0, and the remaining w belongs to both spaces, forcing w=x_f=0. The entire residual θ map is then injective. We construct this exact direct sum next.

## 4. Actual Cauchy packing of the kernel spaces

Choose all a_j distinct nonzero, and σ,C0,C1 nonzero distinct C0,C1 with A_i=σ/C_i distinct from each a_j. Allocate disjoint label sets:
- K=e−1 active singleton labels;
- k−1 groups of e+1 labels each for the k−1 columns of Z, excluding all active labels (if k=1 there are no groups and Z empty);
- e+1 additional disjoint two-label sets for extra generators of T.
The number required is precisely (e−1)+(k−1)(e+1)+2(e+1)=e(k+2)+k≤h+k=t. Any surplus labels unused in this construction. All choices are legal finite assignments.

Each column of Z is supported on its own e+1 label group, with nonzero weights z_j satisfying Σ z_j=Σ a_j z_j=0 on that group. Such weights exist: the two-row matrix with columns (1,a_j) has any two independent, and e+1≥3. Each coordinate can be nonzero on some relation supported on three labels. Thus its kernel is not contained in any coordinate-zero hyperplane; choose one vector avoiding their finite union. Z has rank k−1 by disjoint support, and annihilates exactly the prescribed first two Y rows 1,a.

Choose auxiliary λ_j=0 on every inactive label and λ_m nonzero and pairwise distinct on active labels. Only active target pole outputs are used, so all needed λ_m−λ_j nonzero; the unused inactive–inactive entries multiply b^m=0 identically and are discarded. At this auxiliary limit, on each Z group the K active L_m terms are scalar multiples of functions z_j/(a_m−a_j). The two rescaled D_i^(-1)Z terms are likewise scalar multiples z_j/(A_i−a_j). There are K+2=e+1 distinct poles a_m (active labels not in group), A0,A1, and e+1 distinct group arguments a_j, none equal to any pole. Hence these functions evaluated on the group form an invertible Cauchy matrix (after nonzero scalings). Together across all groups and the disjoint active singleton directions, all L_m and the two D_i^(-1)Z spaces are in direct sum.

Now define T as span of Z plus e+1 vectors v_i each having two nonzero coordinates on its own allocated spare label pair. For each pair, D_0^(-1)v_i and D_1^(-1)v_i independent: their ratio at argument a_j is (σ−C_1 a_j)/(σ−C_0 a_j), injective on the two different arguments because σ≠0 and C_0≠C_1. These directions have disjoint supports from everything previously counted and each other. This realizes exactly the required direct sum. In particular dim T=(k−1)+(e+1)=k+e, while t−dim T=h−e, correct for G. The direct sum count is equality when e(k+2)=h, with no extra dimension claimed otherwise.

## 5. Realize T by physical core basis, and return to actual parameters

Choose Y as basis of ker Z^T, first two rows exactly 1 and a; their independence follows from distinct a. Thus Y has rank c, each y_j actual normalized B vector. Let U=Y(T)⊂C^c, dimension e+1 as ker Y=im Z⊂T. The e+1 pair-supported v_i can be chosen so that first coordinate Σ(v_i)_j nonzero and second/first ratios all distinct nonzero and avoiding the finite forbidden scalar values A_0,A_1: each label pair has different a_j, and varying two nonzero coefficients makes this ratio nonconstant. Normalize these e+1 image vectors to first coordinate1; they give a basis x_0,...,x_e of U (the pair support implies their independence modulo Z). Complete to a basis x_0,...,x_h of C^c, all normalized first1 with distinct nonzero second coordinate, all avoiding A_i (generic choice outside the span and finitely many hyperplanes at each step). Therefore the projection π onto the last h−e coordinate rows in this physical basis has ker π=U, and ker(πY)=T EXACTLY. This establishes the required G, with H coefficient ratios as stated, not an arbitrary chosen regular output matrix. The original chart scalar is indeed second B coordinate times binary C, so a_j and a_u^core are the actual prescribed normalized second coordinates.

Choose σ,C0,C1 and all a values as above; core s_{i,r} at their constant limits avoid all extra limiting σ. At finite internally distinct core C_{i,r} all retained original local quotient conditions can be met generically. First perturb inactive λ_j independently to nearby distinct values (including different from active λ_m), preserving the combined chosen pole/regular minor by continuity of every USED denominator. The proof was only on used active pole rows and regular outputs; no limiting rank asserted for unused inactive targets. Then choose genuine finite nonzero ζ, preserving the combined scaled pole/regular minor. Then finite internally distinct C_{i,r} near the two constants, preserving the same actual rational minor, as in the earlier verified reverse-core proof. Finally perform actual A motion finite ε as there. This yields the desired exact tangent rank because the h fiber variables per extra are eliminated isomorphically and our remaining map is injective (column/equality), or has exact optimal row rank (§2). All last factor classes nonzero by core relation frame. The nonempty-open argument that projected conormal dimensions are h on a genuine generic tuple, and weighted rank identification, is exactly §6 of the earlier partial proof. Arbitrary subsequent h-tail extension preserves the optimal ceil/floor counts separately. This source proves the actual optimal small-e partial rank at the narrow t, not a full h square unless supplied separately, and not an all-format theorem without the other width/room conditions.
