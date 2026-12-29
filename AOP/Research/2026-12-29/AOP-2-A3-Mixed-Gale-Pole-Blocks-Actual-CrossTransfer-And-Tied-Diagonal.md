# Mixed a3 Gale-degree short/long pole blocks: genuine pair transfer and tied diagonal response

30 December 2026 JST. Exact physical first-order transfer lemma for the arbitrary-size conic Gale criterion, supplementing `AOP-2-A3-Mixed-Gale-Degrees-Actual-Generic-Subspaces-BridgeRank-Reduction.md`. This is not a full-rank claim for the global transfer. In particular, the diagonal part of each response is tied to the same coefficients that generate the pole-space response. No independent abstract diagonal channel assumed.

## 1. Baseline block setup

Retain b,c,r,p,q,u,v and the physical two-pivot X chart from the exact conic Gale reduction. In the mixed case let p=k u+h with 0<h<u, P=k+1, and Suppose also kq<v<Pq, with w=Pq-v. Use P distinct poles ζ_j and actual Q values sum of their simple reciprocals. The true L map is -Σ A_j⊗B_j. Choose Y such that the full pole stack B_*:V→C^P⊗C^q is injective. This exists by the common-node dominance construction in the previous note, or by the Vandermonde-power choice with stacked rational basis whenever its stated rank gate holds. Let its actual image Vimage=ker T, choose a full-row-rank quotient T:C^P⊗C^q→W, dim W=w.

Partition the u free-coordinate groups of the X chart: u-h short groups s, each with k pivot pairs and one free f_s, and h long groups ℓ, with P pivot pairs and one free f_ℓ. They partition all r physical labels because u+2p=r. Use X coefficients x_{f_g,a}=1 if row/pair a belongs to group I_g and zero otherwise. Each actual U basis vector U_g is supported in its own I_g and nonzero on every physical label of I_g. Put
    F_g(a,j) = P_a(t_{f_g})/[(t_{i_a}-ζ_j)(t_{j_a}-ζ_j)(t_{f_g}-ζ_j)],
    P_a(t)=(t-t_{i_a})(t-t_{j_a}).
The row index a ranges over the pivot pairs of I_g. This is the literal baseline A_j restricted to the single free coordinate of g and its pivot-pair rows. By the private-pole nonzero minor argument, the rectangular F_g has full row rank on a common nonempty open. Thus F_s short has kernel line ℓ_s⊂C^P, choose nonzero vector representative, and F_h long invertible.

On U_g⊗V the L map lands only in group g rows and equals -(F_g⊗id_q) B_*; diagonal rows land only in I_g and equal diag(U_g) times coordinate restriction v|_{I_g}. The baseline combined M therefore decomposes in these actual groups.

For short s a baseline combined kernel element is exactly U_s⊗v_s with
    B_* v_s=ℓ_s⊗q_s,   T(ℓ_s⊗q_s)=0,   v_s|_{I_s}=0.
Here q_s in Q=C^q, and v_s determined uniquely by q_s whenever the first image condition holds. No claim about rank of the latter coordinate constraints merely from their count.

For long h, the combined baseline map on V is injective since F_h invertible and B_* injective. Normalize its L output by -F_h^{-1}⊗id_q, so the image consists of (B_* v, d_h(v)), where d_h(v)=diag(U_h)|_{I_h} v|_{I_h}. Choose an arbitrary linear extension E_h:C^P⊗Q→C^{I_h} of the linear map d_h∘B_*^{-1} on Vimage. The actual combined cokernel of this long group is identified with W⊕C^{I_h} by
    (x,d) ↦ (T x, d-E_h(x)).
Its kernel is precisely the baseline image: Tx=0 iff x∈Vimage, then d=E_h(x) iff d=d_h(B_*^{-1}x). This is a quotient construction, not a genericity assumption about the diagonal evaluations.

## 2. Actual simultaneous perturbation of free X entries

For every ordered long-target, short-source pair (h,s), and every pivot pair a in I_h, change the free coefficient x_{f_s,a} from zero to ε ξ_{h,s,a}. Keep all other baseline X coefficients unchanged. These are independent parameters of the exact two-pivot chart, so the actual U basis moves by the explicit interpolation formulas and [X,DX] remains full rank. All physical t and pole nodes and Y,V remain fixed.

At all ε, the cross entry of each A_j from source free f_s to target row a in I_h is exactly
    ε ξ_{h,s,a} P_a(t_{f_s})
      /[(t_{i_a}-ζ_j)(t_{j_a}-ζ_j)(t_{f_s}-ζ_j)].
Every other unchanged x entry gives its unchanged A_j formula. Thus the first-order cross block, written as p_h×P, is exactly
    C_{hs} = diag(γ_{hs,a}) F_h diag(g_{hs,j}),
    γ_{hs,a}=ξ_{h,s,a} P_a(t_{f_s})/P_a(t_{f_h}),
    g_{hs,j}=(t_{f_h}-ζ_j)/(t_{f_s}-ζ_j).
All absorbed factors nonzero by distinct actual labels and pole avoidance. The γ entries are therefore independently freely chosen. For a source baseline kernel vector B_*v_s=ℓ_s⊗q_s, the normalized L derivative into long h is
    λ_{hs}⊗q_s,
    λ_{hs}=F_h^{-1} diag(γ_{hs}) F_h diag(g_{hs}) ℓ_s.
The normalization cancels the minus sign in L.

The actual U_s derivative at the two target pivot labels i_a,j_a is, directly from the exact interpolation chart,
    (U_s)'_{i_a}= -ξ_{h,s,a}(t_{j_a}-t_{f_s})/(t_{j_a}-t_{i_a}),
    (U_s)'_{j_a}= -ξ_{h,s,a}(t_{f_s}-t_{i_a})/(t_{j_a}-t_{i_a}).
There is no derivative at the free target label f_h, and no derivative outside the selected target groups. Hence the simultaneous diagonal derivative into I_h is the literal vector d_{hs}(ξ,v_s) with these pivot coefficients multiplied by v_s(i_a), v_s(j_a), zero at f_h. This response is linear in the SAME ξ that defines λ; it is not another free choice.

Consequently the induced actual first-order source→target map in the combined cokernel coordinates of §1 is
    v_s ↦ [ T(λ_{hs}⊗q_s), d_{hs}(ξ,v_s)-E_h(λ_{hs}⊗q_s) ].
Summing over the independently perturbed source-target pairs gives precisely the joint first-order matrix for short combined kernel into long combined cokernel, with other groups unchanged to first order. This follows from the general pivot/cokernel derivative rule: under a constant-rank pivot block at the baseline, the derivative of its Schur remainder on baseline kernel is the original derivative followed by the baseline cokernel projection. Both source and quotient identifications above used actual baseline pivots; no row is counted twice.

## 3. Arbitrary pole-space transfer, with simultaneous nonzero conditions

For each pair (h,s), all entries of the vector F_h diag(g_{hs}) ℓ_s are nonzero on a common nonempty open in physical t and poles, in addition to F_h invertible and all short F_s rank k. Indeed ℓ_s is nonzero and depends only on the source group's nodes and poles (choose a rational kernel chart). diag(g) is invertible and depends on the two free labels and poles. Fix these and vary the two pivot nodes of one chosen target pair a, disjoint from all source labels. As a rational function of these pivot nodes, the corresponding row of F_h has nonzero common scalar P_a(t_{f_h}) and, after fixed free-denominator scaling, form (1/[(x-ζ_j)(y-ζ_j)])_j. Keeping y fixed outside the poles, the vectors as x varies span C^P: a linear relation would be a rational function with independent simple-pole residues at ζ_j, hence all coefficients zero. Thus its pairing with the fixed nonzero vector in question is not identically zero. The same proof applies to each selected row and pair. Each condition is a nonzero rational function on the same irreducible t/pole parameters, on an appropriate source kernel chart; all such nonzero conditions and the ordinary rank opens meet. No disjointness between actual X and Y label partitions is needed: Y may be chosen afterward on its nonempty generic node-open.

With all entries of F_h diag(g)ℓ_s nonzero, multiplying them coordinatewise by the P freely chosen γ entries gives every vector in C^P; applying invertible F_h^{-1} shows λ_{hs} arbitrary. Since different pairs use different actual x_{f_s,a}, these choices are independent across ordered source-target pairs in the same perturbation chart.

This is a genuine physical pole-space transfer parametrization. It does not imply that after adding the tied diagonal response, each map into W⊕C^{I_h} is arbitrary. Also the source subspaces q_s depend on the actual Vimage,T and the source-coordinate zero conditions, so they cannot silently be replaced by independently generic subspaces of Q.

## 4. Unresolved step and possible uses

The remaining exact requirement is a nonzero maximum-rank minor of the joint summed response from all true short-group combined kernels to all true long-group combined cokernels (with any other baseline deficiencies explicitly retained). If its rank is enough to bridge the baseline deficiency, the usual first-order Schur argument would yield the combined Gale criterion. None of this final independence is asserted here. In particular, assigning all short kernel lines ℓ_s equal and treating only the pole component reduces to at most P-1 channels between one common ker T(ℓ) and W; such a simplification can have real dimensional bottlenecks. Different short lines, their actual diagonal zero conditions, and the linked target diagonal response may avoid that bottleneck, but require a proof. This note preserves a concrete exact arbitrary-size transfer formula and shared-rank-open construction, not a proof of general AOP or output from a fixed small rank test.
