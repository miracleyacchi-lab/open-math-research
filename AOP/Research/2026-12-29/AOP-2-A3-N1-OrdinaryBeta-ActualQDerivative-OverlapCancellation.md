# N=1 ordinary β extra-Q derivative into actual W-only cokernel

30 December 2026 JST. Local exact derivative supplement for N=1 unequal chains. It extends the pure β=ℓ_s formula to arbitrary ordinary pole vectors, using source overlap recurrence and the true quotient by η. It is not a joint rank proof.

## 1. Exact data

Use actual source F_s (k by P, P=k+1), kernel line ℓ_s, target invertible F_h, actual normalized cross pole map M=F_h^-1 C_hs, and β=Mℓ_s (arbitrary true cross coefficient vector). As in prior sources let ω_w(d)=Σ_j w_j ζ_j^d/Z'(ζ_j), L=P+2, Λ_s=ω_ℓ(L−1)/ω_ℓ(0), η_s(β)=ω_β(L−1)−Λ_s ω_β(0). Retain generic ω_ℓ(0) nonzero. At N=1 all short chains consist of one Y-block; long chains have two blocks and one W edge. The combined short W-kernel has no lower edges and source data B_*v_s=ℓ_s⊗q_s supported on short blocks. Ordinary W coefficient matrix η (h×m, m=z) has full column; actual long W cokernel Π with kernel im η. Thus after ordinary W equations short data remain arbitrary and long variables zero.

At new Q pole z, write A_s(z),A_h(z),A_hs(z) for exact own/cross rational evaluation columns of previous pure derivative note, B_z true weighted V evaluation. Choose a linear right inverse E_s of F_s with ω_{E_s y}(0)=0 for all y (possible uniquely by complement of kernel ℓ_s). Let λ_s(w)=ω_w(0)/ω_ℓ(0). Then w=ℓ_s λ_s(w)+E_s F_s w.

## 2. Exact derivative and cancellation

Let v_s(ε) actual source lift on its rank-constant L (and if needed own-literal) kernel chart under added pole weight ε. Derivative at zero satisfies
    F_s B_*v_s' = −A_s(z)⊗B_z v_s.
Consequently
    B_*v_s' = ℓ_s⊗q_s' − (E_s A_s(z))⊗B_z v_s
for some unknown q_s'. In a long-chain edge between blocks 0 and 1, Vimage overlap consistency of B_*v_s' gives exactly
    q'_{s,1}=Λ_s q'_{s,0}
              − [ω_{E_s A_s(z)}(L−1)/ω_{ℓ_s}(0)] (B_z v_s)_0,
because the complementary vector has ω(0)=0. No need to solve unknown q'_0. Applying the W overlap functional to β⊗q'_s at that edge gives
    η_s(β) q'_{s,0}
      + [ω_β(0)/ω_ℓ(0)] ω_{E_s A_s(z)}(L−1) (B_z v_s)_0.
After sum across sources and projection Π in target coordinates, the first term vanishes EXACTLY since the η column matrix is killed by Π.

At baseline the normalized cross L-image from source s into target h is β⊗q_s, supported on short blocks only. In N=1 no overlap constraints in such blocks, so it lies in actual target Vimage. Let w_s(β) be the actual V vector with B_* w_s(β)=β⊗q_s (unique by stack injectivity; exact Fourier inverse). Subtract actual target L-image of this fixed vector at the changing Q values. At baseline the cross-minus-target pole difference is ZERO, so the moving target L/W quotient derivative of its projector contributes zero on that difference (same legitimate quotient argument as prior pure case). Differentiate the normalized cross and subtract target image:
    M B_*v_s' + F_h^-1 A_hs(z)⊗B_z v_s
                  − F_h^-1 A_h(z)⊗B_z w_s(β)
  = β⊗q_s' + J_0(z)⊗B_z v_s
                  − F_h^-1 A_h(z)⊗B_z w_s(β),
where J_0(z)=F_h^-1 A_hs(z)−M E_s A_s(z).
Take W overlap then Π, using the cancellation of η q'_0 above. This leaves only explicit actual quantities, linear in the true β coefficients. No unknown source-lift derivative remains in quotient.

## 3. Actual scalar Fourier channel

Define for pole-space vector w
    H_w(X)=Σ_{d=0}^{L−1} ω_w(d) X^d      (one short block, N=1),
    Q_w(z)=ω_w(L−1)−z^{L−1} ω_w(0).
Source vector v_s has scalar short retained polynomial H_ℓ; w_s(β) uses same short coefficient sequence but scalar H_β. Their B_z values on long blocks are the exact cyclic right formula from the prior extra-Q source, common factors Z(z)/(1−z^r), z^{e_long−1}, and short-start sum; block1 factor z^{L−1}. Thus after Π the ordinary β channel has TRUE scalar coefficient
    g^{ord}_{Hs}(z;β) =
       H_ℓ(z^{-1}) [ Q_{J_0(z)}(z)
                   + (ω_β(0)/ω_ℓ(0)) ω_{E_s A_s(z)}(L−1) ]
       − H_β(z^{-1}) Q_{F_h^-1 A_h(z)}(z),
multiplying the same actual long/short right matrix, with the common nonzero factors just stated. All A_hs and M depend linearly on the true β through actual pair coefficient choices as in prior mixed transfer. This coefficient formula is linear in β.

Check the pure case β=ℓ: M−I=D_hs F_s, hence M E_s=E_s+D_hs. Since ω_{E_s y}(0)=0, the explicit source correction cancels Q_{E_s A_s}; the formula simplifies exactly to
    H_ℓ(z^{-1}) Q_{F_h^-1(A_hs(z)−A_h(z))−D_hs A_s(z)}(z),
the previous pure J channel. This validates consistency of signs.

## 4. Actual baseline target literal coefficient for arbitrary β

At physical target label i, Fourier inverse factor is α_w(t_i)=Z(t_i)H_w(t_i^-1)/r for w=ℓ or β; both multiply the same short coefficient sequence value. The literal cross-minus-target-image coefficient is exactly
    C^cross_{H,s,i}(β) α_ℓ(t_i) − C^own_{H,i} α_β(t_i),
where C^cross is the original actual U-column pivot derivative (linear in β via the true cross λ chart), C^own the actual target U-column coefficient; at its free label C^cross=0. This is the true ordinary target literal contribution associated to the same β in §3. It remains tied, not assumed independently selectable.

## 5. Limit of this note

This ordinary derivative formula eliminates source-lift variables and exposes possible additional ordinary/η or spare β directions for N=1 joint literal/W rank. It does NOT establish private-pole independence for arbitrary β, arbitrary target literal rows, or a combined rank theorem. The pure direction and ordinary η image constraint must be respected in any future joint construction.
