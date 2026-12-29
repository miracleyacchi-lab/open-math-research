# Extra rational Q-pole derivative in the a3 mixed Gale transfer

30 December 2026 JST. Exact local physical derivative channel extending the mixed Fourier-chain construction. May offer another route when P=2 (no endpoint-zero spare directions in the earlier Y perturbation). Joint-rank theorem NOT claimed. Uses the preceding actual short→long transfer and its pure-diagonal specialization, with fixed physical t, baseline poles, and Y.

## 1. Actual extra-pole variation and derivative identity

Use mixed short X group s with k=P-1 pivot pairs, long group h with P pairs. Baseline Q_i=Σ_{j=1}^P 1/(t_i-ζ_j), with distinct physical t_i and distinct baseline poles avoiding them. Let ξ be a new pole, distinct from all these nodes. Replace the conic Q-values by Q_i(ε)=Q_i+ε/(t_i-ξ). This is allowed original physical w_i=(1,t_i,t_i²+ε_conic Q_i(ε)) data. We treat ε separately from the conic augmentation parameter and from actual X perturbation.

Let A_g(z) be the column of genuine evaluations for own group g:
    A_g(z)_a=P_a(t_{f_g})/[(t_{i_a}-z)(t_{j_a}-z)(t_{f_g}-z)].
Thus F_g=[A_g(ζ_1) ... A_g(ζ_P)]. Write B_z=Yᵀ diag(1/(t_i-z))V, genuine q×v evaluation on the actual V. Stacked B_* uses baseline ζ_j. The literal own L-block at ε is
    - (F_g⊗id_q) B_* - ε (A_g(ξ)⊗B_ξ).
Here and below V-vector notation identifies its actual physical-coordinate representative when needed. Y,V and U grouped baseline fixed. Its diagonal rows do not change with Q. On a rank-constant source combined kernel chart choose an actual differentiable lift v_s(ε) through a baseline combined kernel vector v_s. (In preceding Fourier regime with source baseline row rank maximal, such local charts exist.) Its L equation derivative is exactly
    (F_s⊗id_q) B_* v_s' = - A_s(ξ)⊗(B_ξ v_s).
There is no need to solve the lift derivative.

Choose the genuine short→long X perturbation coefficients at their BASELINE pure-diagonal values λ_hs=ℓ_s. These coefficients remain fixed as ε varies. Let C_hs=[A_hs(ζ_j)] be their cross block, A_hs(z)_a=ξ_a P_a(t_{f_s})/[(t_{i_a}-z)(t_{j_a}-z)(t_{f_s}-z)], using target pivot pair a. Put M_hs=F_h^{-1} C_hs. The prior pure choice ensures M_hs ℓ_s=ℓ_s, hence M_hs-I factors through F_s:
    M_hs-I = D_hs F_s
for a unique P×k matrix D_hs (F_s full row rank, kernel exactly line ℓ_s).

Normalize the actual target L-cross derivative by -F_h^{-1} in first factor. At ε its image from v_s(ε) equals
    (M_hs⊗id) B_* v_s(ε) + ε (F_h^{-1} A_hs(ξ))⊗(B_ξ v_s(ε)).
Subtract the actual own target L-image of the SAME v_s(ε), normalized by -F_h^{-1}:
    B_*v_s(ε)+ ε (F_h^{-1} A_h(ξ))⊗(B_ξ v_s(ε)).
This subtraction is always legal in the target L-cokernel and likewise corresponds to subtracting its actual combined image if needed. At zero the pole-space difference is identically zero, because B_*v_s=ℓ_s⊗q_s. Its derivative, using the source equation above and M-I=D F_s, is exactly
    J_hs(ξ)⊗(B_ξ v_s),
    J_hs(z)=F_h^{-1}(A_hs(z)-A_h(z)) - D_hs A_s(z).
For the moving target pole quotient, derivative contribution of the projector itself multiplies a ZERO baseline pole difference, so the induced W derivative is simply T_0(J_hs(ξ)⊗(B_ξ v_s)). The unchanged diagonal baseline pure response may be nonzero; this calculation concerns the W component of the actual combined-cokernel projection. At a baseline where target diagonal rows have been filled or one is projecting onto missing-W cokernel, this is the relevant derivative. No artificial independence of combined diagonal components claimed.

This identity eliminates all unknown source-lift derivatives. It works also P=2, unlike endpoint-zero spare β directions. Different extra poles may be linearly combined because this is an ordinary first derivative in the actual Q-values (all poles shared physically).

## 2. A genuine nonzero long-chain pole response factor

Now use the actual Fourier chain setup with L=P+2 and physical t_i roots ordered into disjoint consecutive X groups with adjacent pivot pairs (in particular r>L-1). Define
    ω_J(d)=Σ_{j=1}^P J_j(z) ζ_j^d/Z'(ζ_j),    Z(t)=∏_j(t-ζ_j).
We claim the following rational function of extra pole z is not identically zero on a generic common baseline pole open:
    H_hs(z)=ω_{J_hs(z)}(L-1)-z^{L-1}ω_{J_hs(z)}(0).

Look at a target pivot x=t_{i_a}, y=t_{j_a}, with source free s0=t_{f_s}, target free f0=t_{f_h}. The row difference A_hs(z)-A_h(z) has its ratio to A_h(z)_a equal
    ξ_a P_a(s0)/P_a(f0) · (f0-z)/(s0-z) - 1.
At z=x this is exactly ξ_a(s0-y)/(f0-y)-1, nonzero by the earlier pure diagonal coefficient proof on the common fixed-root pole open. Thus the row difference has a genuine simple pole at x with nonzero residue; no other row (distinct targets' pivot pairs) has a pole there. A_s(z) regular at x because source and target physical label groups disjoint. Consequently J_hs residue at x is a nonzero scalar times F_h^{-1} e_a. The residue of H_hs(z) is the same scalar times
    Σ_j (F_h^{-1} e_a)_j (ζ_j^{L-1}-x^{L-1})/Z'(ζ_j).

This last factor is itself nonzero generic in baseline poles with the FIXED physical roots. Bring the P baseline poles near a private distinct pivot of each long target pair, choosing the other pivot y of pair a rather than x, and unequal fixed scaling distances tending zero. Then row-scaled F_h tends invertible diagonal, so F_h^{-1} e_a has a leading nonzero multiple of the a-th coordinate vector times that small distance. The weighted factor's leading coefficient includes (y^{L-1}-x^{L-1})/Z_lim'(y), nonzero: x,y adjacent physical r-th roots, so y/x has order r, and 0<L-1<r. Other limiting poles distinct. Hence this factor is not identically zero. Its nonempty pole open intersects the prior pure-coefficient and actual-rank opens (no need one particular degeneration satisfy both simultaneously). Thus H_hs(z) has a nonzero residue, proving the claimed genuine rational function. Pairwise all such conditions finite intersection.

## 3. Actual Fourier interval coupling from extra pole

Let the baseline Fourier moments of a physical v be M_d=Σ_i v_i t_i^d/Z(t_i), periodic mod r. With Y column t_i^{e_a}, the actual B_z evaluation equals
    (B_z v)_a = Σ_i [v_i/Z(t_i)] t_i^{e_a} Z(t_i)/(t_i-z).
Divide polynomial Z(t)=(t-z)P_z(t)+Z(z), deg P_z=P-1. Since t_i^r=1,
    1/(t_i-z)=(Σ_{j=0}^{r-1} t_i^{r-1-j} z^j)/(1-z^r).
For z off all physical roots this is exact. Therefore
    (B_z v)_a = Σ_{d=0}^{P-1} [t^d]P_z(t) M_{e_a+d}
         + Z(z)/(1-z^r) Σ_{j=0}^{r-1} z^j M_{e_a+r-1-j}.
Consider an actual residual vector from the previous chain allocation: moments supported only in SHORT chains, with their retained-moment pattern H_{s,N}(t) and independent chain coefficients a_μ (times its source-component κ when relevant), all long moments zero. At any baseline Y block a in a LONG chain ℓ, the local polynomial term vanishes because e_a,...,e_a+P-1 are inside that long chain. Write its position l and start e_ℓ, so e_a=e_ℓ+(L-1)l. Each short chain interval [e_μ,e_μ+D_μ-1] is disjoint from that long interval. Hence for every moment in that short interval, the cyclic exponent in the displayed convolution is e_a-1-(e_μ+d) plus a single multiple ε_{ℓ,μ}r with ε=0 if the short chain precedes the long, else 1; this offset independent of both l,d. Consequently on the long chain
    (B_z v_s)_{ℓ,l} =
       [Z(z) H_{s,N}(z^{-1})/(1-z^r)]
       · z^{e_ℓ+(L-1)l-1}
       · Σ_{μ short} a_{s,μ} z^{-e_μ+ε_{ℓ,μ}r}.
No overlap or moment duplicate omitted: M in each interval is the retained pattern, its polynomial H_{s,N} common across all N-block short chains. This yields a genuine geometric ratio z^{L-1} in l.

Applying the baseline W quotient T (previous last minus next first moment) to J_hs(z)⊗B_z v_s then gives long-chain edge l response exactly
    H_hs(z) [Z(z) H_{s,N}(z^{-1})/(1-z^r)]
       · z^{e_ℓ+(L-1)l-1}
       · Σ_{μ short} a_{s,μ} z^{-e_μ+ε_{ℓ,μ}r},    l=0,...,n_ℓ-2.
This follows by multiplying the first block moment ω_J(L-1) by B value at l minus ω_J(0) times B value at l+1. The displayed rational coefficient is nonzero as a function of z: H_hs(z) nonzero by §2 and H_{s,N} not identically zero (its first moment ω_s(0) nonzero). It is a real physical cross-chain channel into the long W edges, with spectral parameter z^{L-1}. It can mix ANY distinct short and long interval because the sum contains each a_{s,μ} with a nonzero power coefficient for generic extra pole. No fixed chain-diagonal support obstruction like the zeroth-order W map.

## 4. Unresolved joint rank

The extra-pole perturbation uses a single common Q-values vector and hence any sum of such rational channels is constrained by their common extra pole values/coefficients. It is not legitimate to choose an independent extra pole for each source-target response entry while ignoring the other responses. The pure baseline diagonal response, moving quotient, and source constraints must remain accounted when applying the derivative. The formulas above are exact local W components; they do not prove a full joint repair matrix across arbitrary many components, even with arbitrarily many pole terms. They do remove the specific P=2 endpoint-spare limitation locally, and supply a different analytic coupling with potentially useful pole-residue separation. Further needed: a genuine full-rank joint combination on actual residual subspaces and target quotients with all collateral terms retained. No AOP closure claimed from this note.
