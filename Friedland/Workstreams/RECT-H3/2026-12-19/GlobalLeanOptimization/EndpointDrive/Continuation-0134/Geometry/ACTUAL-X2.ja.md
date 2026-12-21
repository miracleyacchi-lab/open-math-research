# V24 §8.49–8.51: exact points of contact

Paper: V24 directly attached in 0113, fixed (pin: V24-SOURCE-PINS).
Main TeX §8.44 (4620ff), §8.49 (4725–4765), §8.50 (4766–4777),
§8.51 (4778ff) and X.2; old (76) cannot be assumed for X.2.

1. On the real basic coordinate bank j, S = D*W′. Its paired-coordinate
   construction uses 2(d−r)+r ≤ p, already the global (74) for j.
   For the two positions in a pair, D₀ weights (u−s₀)⁻¹,(v−s₀)⁻¹
   and D* weights (u−s*)⁻¹,(v−s*)⁻¹ have nonzero 2×2 determinant:
   its cleared numerator is ±(u−v)(s₀−s*). The still-unused labels
   are unchanged. W, D₀W meet D*W′ only at zero. S⊆D*W.
2. The exceptional case has p_j−(d_j−r_j)≤K (strict when B_j>0),
   and K≤M_j−(d_j−r_j). In E/S the image of the basic bank must
   embed into V and the entire map E/S→V must be onto. Choose the
   basic embedding and build an onto map on complements. Thus old
   labels in the basic bank are killed exactly on S, not only in
   dimension. exceptional_basic_projection_0134 proves existence
   of this Y without a genericity hypothesis.
3. Fix the actual old donor U_i and receiver P_g. If P_g|U_i is
   onto and dim(E/W)=dim(B/U_i), lift E/W along a fixed section of
   B→B/U_i and subtract its P_g-component via a section in U_i.
   Lift Y in U_i and add any prescribed W-lift by an extended
   ker(P_g|U_i) correction. The resulting frame J is injective,
   P_g J=Y, U_i ∩ range J=J(W), and J(S)⊆ker P_g. This construction
   is on the same receiver. All the hypotheses are in
   exceptional_donor_frame_0134, including W projection-injectivity
   and the dimension equation.
4. For H₀ use the literal two banks in (78). The j-bank consists of
   independent second vectors in each disjoint independent third
   direction. A third-label functional, followed by the second-label
   functional, proves independence. In the quotient deleting those
   directions the i-bank must still be independent; this is the
   real (74)/(75)/8.5 input, not a dimension count.
5. Use the quotient H₀.mkQ and the tensor subspace of the literal B′
   (not one current third vector per basic mark). The expected gain
   is at least δ_g−B_jℓ by rank-nullity. Independent-vector choices
   are on actual subspaces, then supplied as arguments of the
   original free third maps.
6. Still required for a central Valid: the original (8.5) leading bank
   in the reduced actual third space, exact linear lift of its selected
   arguments with other ordinary columns, common raw chart nonzero
   conditions and final (54)/η/θ/δ readback. No whole X.3/X.4 run before this.

This note distinguishes proof shape from module status. Only a matched
.strict/.kernel pair and .accepted manifest counts as accepted.
