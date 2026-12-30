# Low-degree all-order nodal cycle transport with quadratic stationary complements: exact LL lift, compatibility factorization, and genuine HH third layer

This is an audit-ready algebraic/physical local transfer result, NOT a full low-degree AOP theorem. It addresses the major gauge obstacle for using third-order transverse HH directions when q<C. Unlike simply killing a dominant second-order block, it gives an exact finite-parameter curve-only factorization and an ordered two-parameter determinant limit. Global owner packing, real graph complement connectivity and exceptional/final mask compatibility remain separate obligations. It reuses the accepted actual shared nodal curve, interpolation pivots, effective kernel factorization, low-row derivative lemma and physical determinant interpretation.

Set p+q=M−1, 2≤q<C≤2q−1, p≥C+1, D=C−q. Let ordinary low rows have degree p, high rows p+1, lowcols q, highcols q+1, actual connected no-LL coordinate edge graph as before. All pure edge labels on the genuine nodal curve, coordinate polynomial space H_M(κ), γ=(−1)^M κ. All standard generic nonzero label and actual Hermite determinant conditions retained (including occupied intermediates). Work over C.

## 1. Low-row cycle prescription and its true constrained label parameter space

Partition the low rows into directed cycles φ of length≥2. For each row u write its actual root polynomial as
    E_u(z)=A_u(z) B_u(z),
where A_u monic degree p−2 consists of the p−2 MOVING row owner labels, and B_u monic degree2 of its two distinguished STATIONARY row owner labels. Impose exactly
    B_u(0)=B_{φ(u)}(0)≠0
within each cycle. This is one common nonzero product of the two stationary labels per cycle; no equality of individual labels is required. The actual low-row A motion at its mark s is toward e_{φ(u)} with coefficient
    Z_{u,s}=B_u(s)/B_{φ(u)}(s).
All denominators nonzero by distinct actual label open. In particular Z=0 at each stationary B_u root. This is a true scalar coordinate variation of each mark.

This graph-label constraint parameter space is irreducible: for each low-row cycle choose common product b≠0 and one free nonzero stationary root per row, the other root b divided by the first; every moving edge label and every edge not incident to low rows is free separately. Graph sharing is respected because a low-row edge is the SAME edge label at its highcol endpoint, never independently chosen at that endpoint. Generic distinct roots remain possible. If the graph left after removing these stationary edges is connected on all the relevant vertices, then generic full vertex products H_i,K_j (one total product equality) are still attainable: first fix stationary root values with the pair/cycle product equalities, then the remaining connected graph edge torus map realizes all adjusted vertex products by a spanning tree. Thus the usual virtual T0 generic rank opens pull back under that literal connected-remaining-graph gate. This source does NOT assume this graph connectedness without proof. Individual local rank witnesses below vary only the explicitly free moving labels and stationary product/root variables, and use finite open intersection on this true parameter torus.

Use two scalar deformation parameters ε (small physical deformation) and t (scale ALL bounded primary effective high-row/high-col motions). Every lowrow mark has A=e_u+ε Z e_{φ(u)}. Every highrow mark may have arbitrary target lowrows u; prescribe its INEFFECTIVE velocities in the special actual form
    Ξ_{i,e,u}=Q_{i,u}(s_e)/B_u(s_e),    Q_{i,u}∈H_2(B_u(0)).
Here Q freely varies in its two-dimensional nodal quadratic space separately for each chosen highrow/target pair. Add t times arbitrary primary velocities X^0_{i,e,u}. Thus actual highrow A=e_i+ε Σ_u(Ξ+tX^0)e_u. Highcol B=e_j+ε Σ_v(Υ+tY^0)e_v, with Υ any ordinary genuine ineffective interpolant V∈H_q(D_v(0)) for each lowcol target v; lowcol labels untouched. These are literal actual point motions (no invented tangent columns). Highrow/col support sets and velocity scales may be chosen later; ε,t arguments work for all finite specified scalar coefficients.

## 2. Exact finite LL conormal parameterization, including cyclic wrap

Fix one LL coordinate source (w,v), lowcol root polynomial D_v degree q, ω=γ/(H_w K_v), and define f_{u,w}(z) to be zero if u,w in different cycles, else
    f_{u,w}(z)=(-ε)^d A_w(z) B_u(z),
where d∈{0,...,cycle_length−1} is the directed distance from u to w. Then take the exact LL solution for this source
    F_{u v}(z)=f_{u,w}(z) D_v(z)(z−ω),
and all other lowcol entries zero for this source. Every such polynomial is in H_M because A_w B_u degree p has the SAME constant/top ratio as E_w=A_w B_w (all B constants equal within the cycle).

At a root s belonging to row u, the required actual row-arm equation is F_{uv}(s)+ε Z_{u,s}F_{φ(u),v}(s)=0. If w≠u on its cycle, the two path distances are d,d−1; terms cancel by Z B_{φ(u)}(s)=B_u(s). If w=u, the direct path and wrap path d'=length−1 both contain the factor A_u(z) B_u(z)=E_u(z) at s after multiplying by the value identity for Z, so vanish there separately. This covers every cycle including lengths2,3 and longer, all ε, no infinite series, no division by a possibly zero wrap factor. Column-arm roots are enforced by D_v, since lowcols stationary. No LL owner exists. At ε=0 these lm source solutions are exactly the original independent LL basis. The LL curve-value constraint system has maximal row rank there, l(p+q) independent constraints per lowcol, so nearby its kernel dimension is exactly l; the displayed independent sources remain a basis. Thus we have an exact analytic choice of baseline LL coordinates and their lifts, including all cyclic effects, rather than an arbitrary first-order homogeneous gauge.

For subsequent exact lifts define actual row-path value polynomials for highrow i and mark e:
    ℘_{i,w,e}(z)= ε Σ_u (Ξ_{i,e,u}+t X^0_{i,e,u}) f_{u,w}(z),
and let P_{i,w}(z) be its unique degree≤p interpolation at the p+1 actual highrow roots s_e. For the ineffective terms this interpolant is known as an entire polynomial:
    P^I_{i,w}(z)=ε Σ_{u in cycle(w)} (-ε)^(dist(u,w)) A_w(z) Q_{i,u}(z).
Indeed each term has the exact required values because Ξ=Q/B_u. Its constant/top ratio is E_w(0), so P^I∈H_p(E_w(0)) at EVERY ε. The primary part is t times an arbitrary interpolant ε times analytic polynomial in ε, starting at the ordinary direct primary interpolation for u=w. Define similarly
    ℛ_{j,v,e}(z)=ε(Υ_{j,e,v}+tY^0_{j,e,v})D_v(z),
V_{j,v}(z) degree≤q interpolating its values at all q+1 highcol roots. Its ineffective part is in H_q(D_v(0)), and primary part is t times ε times the direct primary interpolation. Exact effective functionals of P,V are therefore BOTH divisible by εt, not merely to leading order.

## 3. Exact finite HL/LH intermediate lifts, including occupied derivative

For brevity fix source (w,v), write P=P_{i,w}, V=V_{j,v}, f_u=f_{u,w}. Let R(z) be the degree≤p+1 nodal polynomial (constant/top κ/D_v(0)) interpolating at every highrow root s
    R(s)=(s−ω)P(s).
Then F_{iv}=−D_v R is the exact HL curve-only lift. Row root equations follow from the definition of ℘/P; lowcol roots from D_v. At a genuine occupied HL mark, its shared root gives a duplicate value and an actual derivative instead. Differentiating the polynomial row-arm expression, then using D_v'(s)≠0, gives precisely the same datum R(s)=(s−ω)P(s), because the lowcol is stationary and the row-path terms are divisible D_v. This is the accepted intermediate interpolation mechanism. The corresponding highrow/lowcol Hermite matrix is nonsingular by H_iK_v≠γ; interpolation in this nodal degree p+1 space is unique. In particular if P nodal relative E_w, R=(z−ω)P.

Let L(z) be the degree≤q+1 nodal polynomial (constant/top κ/E_w(0)) interpolating at every highcol root τ
    L(τ)=(τ−ω)V(τ).
Then define F_{uj}=−f_u L for every lowrow u. Its actual row-arm condition follows from the exact f path cancellation at that row's roots (§2), now multiplying by L; col-arm condition follows from the V datum. At an LH owner of label τ in lowrow u, its actual row and col A/B motions give the exact evaluated polynomial
    −[f_u(z)+ε Z_{u,τ} f_{φ(u)}(z)]
      [L(z)−(z−ω)ℛ_{j,v,e}(z)].
Both brackets vanish at τ by the path row-value identity and the highcol interpolation, so its curve derivative vanishes exactly. This verifies occupied LH derivative, including cyclic wrap term and actual mixed owner product. Since at ε=t=0 the intermediate LH Hermite systems are nonsingular H_uK_j≠γ, these exact solutions give the analytic intermediate lifts (or solve the simultaneous invertible intermediate block, which remains invertible nearby). If V nodal, L=(z−ω)V. No low-row A change is silently dropped.

## 4. Exact finite HH compatibility and the ordered t-normalization

At HH cell (i,j), its row-root RHS from the already defined LH cells is P(s)L(s), and its col-root RHS from HL cells is V(τ)R(τ). The local HH row/col/curve-derivative consistency has one scalar residual after its actual rank-M pivot. The pivot coefficients on the unknown F_{ij} use only the original distinct physical curve labels, so can be chosen independent of ε,t. At an occupied HH mark e with label τ, the actual polynomial evaluated at its moved A/B labels has expression
    F_{ij}(z) − ℘_{i,w,e}(z)L(z)
               − ℛ_{j,v,e}(z)R(z)
               + (z−ω)℘_{i,w,e}(z)ℛ_{j,v,e}(z).
The actual curve derivative is its derivative at τ. The apparent derivatives of ℘ and ℛ cancel because the coefficients multiplying them are −L(τ)+(τ−ω)ℛ(τ)=0 and −R(τ)+(τ−ω)℘(τ)=0 by the interpolation data. Thus the derivative residual depends only on P,V and their ordinary Hermite data in exactly the same way as in the accepted effective factorization, not on additional path derivative variables. Empty HH uses only its distinct row/col values.

If P nodal relative E_w, R=(z−ω)P and the candidate F_{ij}=P L satisfies all actual row and col values. Its evaluation at the moved occupied mark factors as
    (P−℘_{i,w,e})(L−(z−ω)ℛ_{j,v,e}).
Both brackets vanish at τ; derivative zero. If V nodal, the symmetric candidate F_{ij}=R V has the same exact cancellation. Hence the literal bilinear compatibility residual factors through the two effective nodal quotient scalars, with the SAME normalized shared product-Cauchy coefficient as the earlier single-step theorem (its row/col Hermite data and owner derivative are identical). This is exact at finite ε,t. By §2 each effective scalar is divisible by ε t. Therefore EVERY HH compatibility row on this exact LL basis has a factor ε² t²; after division it is
    T0 + O(ε),
where T0 is the actual earlier normalized virtual product-Cauchy matrix for the DIRECT primary motions and the same vertex products. Extra primary path terms are higher powers of ε, independent of t after normalization. No third-order residual from purely ineffective paths competes with T0. This is the central new property.

At t=0 both P,V nodal and the exact F_{ij}=(z−ω)P V solves all HH curve constraints. The exact physical transverse evaluation at its owner is then
    (z−ω)(P−℘_{i,w,e})(V−ℛ_{j,v,e}).
It includes the genuine mixed owner term. The exact HL transverse evaluation at t=0 similarly is −D_v(z−ω)(P−℘), and LH from §3 becomes
    −(z−ω)[f_u+ε Z f_{φ(u)}](V−ℛ).
Thus the residual physical matrices are analytic in ε,t in the chosen actual LL basis and local pivots. For a future nonzero leading detector minor, one may first divide the HH curve-only compatibility rows by ε² t² for nonzero parameters, then take t→0 at fixed small nonzero ε. ALL remaining full-transverse rows have finite t→0 limits, in which effective pollution is precisely absent. Then take ε→0 using the displayed exact evaluations and their rowwise orders. If the normalized matrix minor is nonzero in this ordered limit, it persists at actual finite ε,t (choose a sufficiently small nonzero ε, then sufficiently small nonzero t). This is a legitimate existence proof and is not the invalid act of dividing a third-order HH row with unremoved second-order effective terms. No claim of a full such minor yet.

## 5. Actual local transverse rank of the quadratic restricted motions

For each HH or HL owner e at label τ and highrow i, target lowrow u, the direct bracket from its ineffective velocity is
    A_u(z)[Q_{i,u}(z)−Ξ_{i,e,u} B_u(z)].
The quadratic factor is nonzero generically, belongs to H_2(B_u(0)), and has root τ. Its other root is β=B_u(0)/τ (nonzero, distinct from τ on a generic open). Up to nonzero scalar it is (z−τ)(z−β). For the path to the successor w=φ(u), its bracket is the SAME quadratic times A_w, with opposite ε-path sign; more generally this holds along every path of that cycle. The common product condition keeps β fixed across the path.

For an LH owner in lowrow u, its direct leading polynomial uses E_u. For the next-row path its bracket is
    A_{φ(u)}(z)[B_u(z)−Z_{u,e} B_{φ(u)}(z)].
Again the quadratic factor is rooted τ with other root β=B_u(0)/τ. It is nonzero generically (B_u and B_{φ(u)} not equal); at a stationary owner τ is itself a B_u root and Z=0, so the formula is still nonzero. The additional wrap term to the direct source appears only at order≥cycle_length+1≥3 in the LH transverse equation. There is no missing first-order change.

We use the true tangent T of dimension C+2, J=span(v(τ),v'(τ)). At a specified owner, choose its stationary product so β is a generic true curve point OUTSIDE T (if stationary owner, the other stationary root is generically outside T; if highrow owner or moving LH owner, product is free relative to τ). This is possible because the actual curve spans W and T is proper. The actual moving labels A_u and A_{φ(u)} are freely independent sets of p−2 roots, despite coincident B constants. This suffices for all following rank opens. If u stationary owner, its first-order E_u already contains β; if moving, its first-order E_u does not, but β is still outside T. In either case its first-order tangent restriction S_e has dimension q by the actual generic root-divisor argument, using arbitrary generic E_u row labels allowed by the pair/cycle product constraint.

For an ordinary HH owner with only ONE highrow ineffective target u (and ordinary Y target lowcols), the direct transverse polynomial is (z−ω)A_u b_e(z) R^Y_{e,v}(z), where b_e is the rooted quadratic and R^Y degree q rooted at τ. The fixed-divisor space with A_u b_e(z)(z−τ) has dimension q. Since β∉T and the p−2 A_u roots are generic independent curve labels, it restricts injectively to T/J, giving a direct q-dimensional S_e. For q distinct target lowcols the variable-extra-root hyperplanes in this space are not all equal, giving q separate actual direct detector vectors by linear Hall/Rado. This is the earlier boundary degree argument, used for the q-dimensional image rather than all C.

Let T_*⊂T be the lift of its missing D-dimensional annihilator in T/J. The next-row path polynomial (one extra ε order) uses A_{φ(u)} b_e instead of A_u b_e, and the successor's ω. The new root β is outside T_*. In W/J modulo T_*, choose the p−2 independent moving labels A_{φ(u)} and one extra ω successively independently together with β: total p additional root directions allowed, because M−D−2≥p exactly from D≤q−1. Hence the divisor subspace with that extra root has onto restriction to missing D directions. The V variables at D distinct lowcols are free, and their products control ω independently (no LL). Thus at the HH owner the N_e rows annihilating S_e have a true third-order leading missing layer of rank D achievable along successor row, while all direct order2 coefficients vanish in N_e. Due to exact t→0 normalization there is no remaining lower-order effective pollution. For LH owner the SAME argument with its first-order E_u-defined S_e gives missing D at second order; β outside T_* and independent successor A roots supply the needed rank, no arbitrary transverse assumption.

The restricted quadratic X motions also retain full C determinants where the original scheme requires multiple distinct target lowrows and FIXED degree-q side:
- For HL owner with lowcol v fixed, divisor is D_v(z)b_e(z), degree q+2 with τ double, β outside T. For HH with fixed Y bracket S^Y degree q root τ, divisor is S^Y(z)b_e(z), same degree. The remaining factor A_u(z)(z−ω_u) of degree p−1 ranges, as the actual p−2 moving root labels of row u vary, over the whole monic affine slice with the needed constant/top ratio: any generic monic polynomial of degree p−1 with that constant has one simple root ω_u and after dividing by it the remaining A_u gives exactly the required product relation ω_u=γ/(H_u K_v) (and fixed B(0)). Thus its linear span is the corresponding nodal degree-(p−1) space. The fixed-divisor H_M subspace has dimension p−1, and its true restriction rank is C (p≥C+1), choosing β and the other fixed degree-q roots genuinely generic. For C distinct target lowrows, the relevant A_u root sets remain independent free actual labels even in a common cycle (only B products are tied); their attainable individual vectors each span C. Successive independent choice yields a nonzero local C×C determinant. The free quadratic Q_{i,u} scales the nonzero b_e factor, and all local determinants may be imposed as nonempty opens on the common irreducible graph-label/velocity family. This replaces the earlier unrestricted p-dimensional X hypothesis where necessary, rather than pretending the quadratic subspace itself is C-dimensional at a single target.

## 6. Precise remaining global obligations

The preceding formulas prove genuine all-order curve compatibility divisibility, direct q and successor D transverse layers for ordinary HH one-target stars, corresponding LH layers, and fixed-q-side multiple-target rank C. They do not themselves prove that all necessary ordinary/exceptional owner detector selectors can be allocated simultaneously on a residual conormal. For LH the previously established row-pair private strip construction is adapted using cycles with disjoint adjacent highcol neighborhoods; its local Schur determinant uses the direct and successor-layer rank just proved, and its stable reserve rows require both predecessor and target have noHH neighbors. For HH the direct/successor slot packing and actual higher-order Schur elimination (including exceptional private/ALT owners) remain to be constructed. The vertex-product torus requires the literal connected-moving-edge graph gate after stationary edges are fixed; all graph degrees and support selections must still be justified. Neither the ordinary q<C global rank, arbitrary core, nor AOP/Lean completion is asserted here.

A future complete proof must produce the actual combined normalized finite determinant under the ordered t then ε limit of §4, and must retain the exact true coordinate selection on its virtual conormal residual. No numerical rank experiment is used in this local/all-order source.
