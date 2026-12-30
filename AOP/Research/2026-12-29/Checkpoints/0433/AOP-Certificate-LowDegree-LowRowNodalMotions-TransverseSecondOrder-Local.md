# Low-degree transverse range: genuine low-row motions and second-order detector quotient

This is an exact local/first-order expansion beyond the previous p,q≥C+1 detector gate, not a full low-degree or arbitrary AOP theorem. It identifies a way to access extra transverse W directions at a low-row/high-col owner even when q<C. The global placement and joint rank of the new second-order detectors remain open.

Use the actual shared nodal pure curve H_M(κ) and coordinate degree graph p+q=M−1, no LL owners, curve-only compatibility as in the accepted sources. The previous ineffective high-col B motion for a single LL target coefficient has genuine transverse polynomial in

    L_e = {P∈H_M : E_u(z)(z−τ_e) divides P(z)}

at an LH owner e=(low row u, high col j), dim q, where E_u=P_u degree p and τ_e the shared owner root. Its actual transverse evaluation rank is min(C,q). The single-target ineffective motion image is further cut by the extra root ω, hence min(C,q−1), as exactly proved previously. 

## 1. Recovering the full q-dimensional LH first-order range using varying extra roots

Suppose q≥2 and C≥q. The true transverse evaluation on L_e is injective generically (rank q). For a target low col v, the ineffective B motion detector spans exactly the hyperplane L_e∩{P(ω_v)=0}, with ω_v=γ/(H_u K_v) from actual vertex products. At different generic low-col products these hyperplanes need not coincide: divide out E_u(z)(z−τ_e) to obtain a nodal degree-q space of dimension q; its polynomial evaluation at variable nonzero ω is not a constant projective functional for q≥2 (the space has at least two linearly independent polynomials). Thus choose q target cols with their hyperplanes not all equal. From q subspaces all dimension q−1, whose sum has dimension q, independent vectors can be chosen one from each: for any ≤q−1 subset the sum dim≥q−1≥size, for the full collection sum dim q; this is elementary linear representative selection (Rado). The actual independent velocity variables for a fixed owner and distinct target cols realize those chosen vectors on the true transverse quotient. Therefore q distinct target cols suffice for a genuine q×q first-order detector rank-open at this owner, even though each single target supplies only q−1 directions.

For each low row u, its p LH owners are in distinct high cols and hence have independent col-motion parameter groups. Choose a common strip of p q low cols and assign q target slots to each of those p local owner detectors for the local witness; their actual coefficient blocks can be made independent as above. Finite open intersection across rows, with common shared actual col velocities, yields all these first-order rank q components simultaneously on a rectangular strip of p q columns. Ineffective motions preserve the full leading curve-only compatibility exactly. This is the same strip argument of the central theorem, but now recovers q true transverse components per LH owner when C≥q, rather than incorrectly requiring each target to supply all C. The residual C−q transverse directions per owner remain.

The q=1 case is separate: the ineffective detector image at any one target is zero. Do not infer the preceding rank q in that case.

## 2. Actual low-row A motions and exact LL first-order lift

Allow additional actual A motion of individual marks of a LOW row u into another low row u'. These motions are not among the high-row effective X variables. Let P_u degree p be its actual row-root polynomial, E=P_(u') degree p, and D a target low-col degree q polynomial. For one baseline coefficient c_(u',v)=1 the polynomial is F0=E D(z−ω), ω=γ/(H_(u')K_v).

For prescribed genuine low-row mark scalar motions X_e at its p row roots s_e, choose the unique U in H_p(E(0)) interpolating

    U(s_e)=X_e E(s_e).

This interpolation is generically invertible: H_p has dimension p, and the only possible degree≤p nonzero polynomial vanishing on all P_u roots is a scalar multiple of P_u; it belongs to H_p(E(0)) iff P_u(0)=E(0), equivalently H_u=H_(u'), a nontrivial product equality excluded on a generic open. Thus U is freely selectable in the nodal degree-p polynomial space via actual independent scalar velocities.

The exact LL first-order physical lift can be chosen as

    F_uv^(1)(z) = −D(z)(z−ω)U(z).

It is in H_M by the literal constant/top product condition, has all true col-root data zero and its row-root values are exactly −X_e F0(s_e). No LL owner exists by our graph assumption, so these are all local constraints; the difference of any two lifts is the homogeneous one-dimensional LL conormal. Low-row A motions do not alter LH or HL first-order polynomials: the additional row-arm RHS in a high column is zero at baseline (all nonLL entries zero), and HL concerns high-row A motions, not low-row ones. In particular every HH second-order curve-only compatibility uses only the established HL/LH first-order polynomials and the high-row/high-col actual mark motions, so the additional low-row A motions do NOT alter T0. This follows directly from the actual conormal equations, including derivative at an HH owner whose row is high.

## 3. True mixed second-order LH owner polynomial with low-row A and ineffective high-col B

Pair one such low-row motion (parameter ξ) from u toward u' with actual ineffective B motion of marks of its high col j toward low-col v (parameter η). The latter has interpolation V∈H_q(D(0)), with its true first-order low-row/high-col response −E(z−ω)V using source row u'. The former has LL response just proved.

In occupied LH cell (u,j), the ξη polynomial candidate is exactly

    F_uj^(ξη)(z)=(z−ω) U(z)V(z).

It lies in H_M by node relation and fits all actual selected row/col root values: at row root s it equals X_e E(s)(s−ω)V(s), at col root t it equals Y_f D(t)(t−ω)U(t). At their shared owner τ, including if BOTH of its low-row A and high-col B labels move, the true mixed derivative equation is satisfied by the same product cancellation as before:

    [(z−ω)UV]' − X_e[(z−ω)EV]'
      −Y_e[(z−ω)UD]' + X_eY_e[(z−ω)ED]' =0 at τ,

using U(τ)=X_e E(τ), V(τ)=Y_e D(τ). This is the actual W curve derivative equation, not an invented higher derivative. The local baseline LH Hermite matrix has M value/derivative conditions and is invertible under its unchanged actual product gate, so the mixed lift polynomial is exactly the displayed one under this LL gauge.

Therefore the actual mixed transverse evaluation at this owner comes from

    (z−ω) [U−X_e E] [V−Y_e D].                           (L)

Each bracket is a genuine nodal polynomial of its respective degree with root τ, and each is freely selectable in that rooted nodal space via the actual motions (choose the desired zero-at-owner polynomial itself, that owner's scalar then zero). The product is exactly in H_M and vanishes twice at the owner, as required.

## 4. First-order gauge independence and the extra local detector quotient

Let S_e⊂C^C be the image of L_e under the genuine transverse evaluation map at owner e. For C≥q this image has dimension q as above. Take actual transverse left-kernel linear combinations N_e of dimension C−q annihilating S_e. Each such transverse condition vanishes at first order for EVERY baseline LL coefficient and any high-col B motion, even after arbitrary first-order homogeneous LL lift choices (low-row A motion adds nothing at that order in LH). Thus the mixed second-order coefficient in these selected physical transverse row combinations is independent of the first-order LL homogeneous gauge: changing that gauge can contribute only through the same first-order L_e detector image, which they kill. This is the standard necessary-condition use of the leading Schur residual, not a claim all higher equations solved.

If p≥C+1, choose the V−Y_eD bracket generic and fixed of degree q with simple nonzero roots including τ. The remaining U−X_e E varies over its degree-p rooted nodal space, so polynomials (L) range over the H_M annihilator subspace with divisor (z−ω)(V−Y_eD)(z−τ) of degree q+2. Its dimension p−1. Generic actual transverse evaluation rank min(C,p−1)=C by the same genuine-curve-root independence argument: the additional q−1 bracket roots and ω are freely generic as products are varied, and can span the needed quotient of the actual W tangent. Consequently after restricting evaluation to the C−q left-kernel physical combinations, the image has all C−q dimensions. This proves a genuine local second-order detector surjectivity onto the previously missing transverse quotient at an LH owner. Its virtual coefficients concern source LL row u' rather than necessarily the owner's own low row u.

Analogous low-col motions give the transposed result for p<C,q≥C+1.

## 5. Exact remaining hurdle

The first-order strip repair and this local second-order quotient do not automatically imply whole owner rank. New low-row motion variables are shared across that row's p actual marks, and the high-col ineffective motions across multiple owners. One must choose genuine common supports/parameters to realize enough independent second-order quotient rows on the actual residual conormal, while controlling their interactions with the already described HH transverse detectors and any first-order selected rows. We have not exhibited such a global placement matrix. The curve-only T0 remains exact, but generic local surjectivity and the abstract union support capacities do not by themselves prove that remaining determinant. No low-q full AOP conclusion is claimed.