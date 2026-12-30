# Genuine all-mark effective motions and nodal-kernel transverse detectors

This extends the accepted shared-nodal curve-only compatibility theorem from one designated mark per high vertex to arbitrary actual A motions of high-row marks and arbitrary B motions of high-col marks into low vertices. The resulting curve-only second-order compatibility factors through exactly one effective scalar per high/low row pair and one per high/low col pair. Ineffective motions can therefore be used for actual transverse W detector construction WITHOUT altering that compatibility. Supports may include the SAME high-high owner on both directions; its actual mixed derivative term is treated below. Full transverse joint rank is not yet proved.

Use notation from AOP-Certificate-SharedNodalCurve-ActualCurveOnly-AllOccupied-ExactCriticalRank.md. Actual physical nodal curve coordinate functions span H_M(κ), γ=(−1)^M κ. On LL cell (u,v), write E=P_u,D=Q_v, roots and products H_u,K_v, degrees p,q, and ω=γ/(H_uK_v). Its baseline dual polynomial for scalar c_uv=1 is

    F0(z)=E(z)D(z)(z−ω).

Work first with a single such variable; all linear combinations follow. Fix high row i with root polynomial P=P_i of degree p+1 and root product H_i, high col j with Q=Q_j of degree q+1 and product K_j. At each actual row-i mark e of root s_e, allow A motion X_e into low row u. At each actual col-j mark f of root t_f, allow B motion Y_f into low col v (all at same small parameter ε). If a mark is the owner of an HH cell, its physical A and B labels may BOTH move; the exact curve derivative condition then includes the genuine mixed product term at order2.

Assume distinct nonzero edge parameters and nonzero intermediate Hermite determinants, i.e. H_i K_v≠γ, H_u K_j≠γ, as before. All calculations hold on a nonempty generic rank-open. For a fixed u,i the quantities E(s_e) are nonzero since the row mark sets are disjoint; similarly D(t_f)≠0. Thus the actual scalar motion vectors are equivalent to freely specifying interpolation polynomials below. No arbitrary W labels are introduced.

## 1. Effective X and exact high-low first-order polynomial

Let U(z) (deg≤p) be the unique ordinary interpolation polynomial at the p+1 distinct row roots s_e satisfying

    U(s_e)=X_e E(s_e).

Let U_p denote its coefficient of z^p. Define the exact effective scalar

    X_eff = Σ_e X_e E(s_e)(s_e/H_i−1/H_u)/(s_e P'(s_e))
          = U_p/H_i + U(0)/(H_u P(0)).

The equality follows by ordinary partial fractions U/P: leading coefficient sum Σ U(s_e)/P'(s_e)=U_p and at zero Σ U(s_e)/(s_e P'(s_e))=−U(0)/P(0). This functional is nonzero on the freely selectable polynomial U. Since P(0)=(−1)^(p+1)H_i and E(0)=(−1)^p H_u,

    X_eff=0   iff   U(0)=E(0) U_p.                            (X)

Thus the ineffective X motions are canonically the p-dimensional nodal polynomial space H_p(E(0)) (allow leading coefficient zero; any nonzero E(0) is allowed). Constant motion X_e≡1 gives U=E and is ineffective, as expected for a whole row coordinate move.

Put ρ=γ/(H_iK_v), ω=γ/(H_uK_v). The unique first-order F_iv polynomial in the true HL cell is the sum of the single-mark interpolation formulas (3) in the preceding curve-only source. At an owner shared by i,v, one uses the actual derivative datum instead of the duplicated radial as there; after common-factor cancellation the formula is valid for each actual moved mark. With A_e(z)=P(z)/(z−s_e), a_e d=ρ s_e and cd=ω, it is exactly

    F_iv^(1)(z) = − D(z) Σ_e
        X_e E(s_e)(s_e−ω)/(P'(s_e)s_e(1−ρ))
              · A_e(z)(z−ρ s_e).                           (1)

Indeed evaluate at the row root s_e (or differentiate if that root is the occupied owner), and note all other multiplicity constraints are enforced. The denominator 1−ρ is the actual HL Hermite pivot condition. Writing (z−ρ s)/(z−s)=1+(1−ρ)s/(z−s) gives

    F_iv^(1)(z)=−D(z) P(z) [
       (U_p+ω U(0)/P(0))/(1−ρ)
       + Σ_e U(s_e)(s_e−ω)/(P'(s_e)(z−s_e)) ].

If X_eff=0, (X) implies ω U(0)/P(0)=−ρ U_p. Also exact partial fractions give

    (z−ω) U(z)/P(z)
      =U_p+Σ_e U(s_e)(s_e−ω)/(P'(s_e)(z−s_e)).

Therefore for any ineffective actual X motion the entire true first-order polynomial simplifies to

    F_iv^(1)(z)=−D(z)(z−ω) U(z).                           (2)

This identity is polynomial, not merely pointwise at roots, and holds with occupied intermediate owner derivative.

Symmetrically let V(z) deg≤q interpolate Y_f D(t_f) at all Q roots, V_q its top coefficient, and define

    Y_eff = Σ_f Y_f D(t_f)(γ t_f/K_j−γ/K_v)/(t_f Q'(t_f))
          = γ [ V_q/K_j + V(0)/(K_v Q(0)) ].

Then Y_eff=0 iff V(0)=D(0)V_q, and the exact ineffective LH first-order polynomial is −E(z)(z−ω)V(z). This holds whenever the same actual LH pivot H_uK_j≠γ.

## 2. Exact compatibility vanishes if either side ineffective (including same moved owner)

For arbitrary Y, write its unique LH solution as F_uj^(1)=−E(z) R(z), where R is degree≤q+1. Since F belongs to H_M, R(0) is κ/E(0) times its coefficient of degree q+1. Its data at ALL high-col roots satisfy

    R(t_f)=Y_f D(t_f)(t_f−ω).

If the root belongs to the occupied intermediate LH owner, this same datum is obtained by dividing its actual derivative interpolation equation by E'(t_f); E has simple such root. Other row roots are already contained in E. This is the previous exact first-order formula in a convenient factor form.

Suppose X_eff=0. At the HH cell the candidate second-order mixed lift is

    F_ij^(2)(z)=U(z) R(z).

It lies in H_M: U degree≤p with constant/top E(0), R degree≤q+1 with constant/top κ/E(0), total degree M and constant/top κ. At every high-row root s_e, U(s_e)=X_e E(s_e) gives the required mixed row-arm value −X_e F_uj^(1)(s_e). At every high-col root t_f, the displayed R data gives the required col-arm value −Y_f F_iv^(1)(t_f), using (2). These hold even if the values coincide at an actual shared owner. Unmoved row/col roots simply have motion scalar zero.

If the HH cell has owner root τ, write its actual A/B motion scalar X and Y for the chosen (u,v), so U(τ)=X E(τ), R(τ)=Y D(τ)(τ−ω). The actual curve derivative equation at this owner expanded to mixed order is

    (UR)'(τ) − X(ER)'(τ)
       − Y[(D(z)(z−ω)U(z))']_(z=τ)
       + XY[(E(z)D(z)(z−ω))']_(z=τ)=0.

This is an identity: expand each derivative and substitute the two exact value relations. All terms cancel, regardless of whether neither, one, or BOTH physical factor labels of this owner move. In particular the last XY term is the TRUE mixed term of that owner's actual derivative equation, not discarded. Thus the candidate solves the genuine HH curve-only compatibility whenever X_eff=0, for arbitrary Y. The symmetric argument shows compatibility vanishes whenever Y_eff=0, for arbitrary X.

At first order all LL entries can be kept as their baseline scalars, all HH entries are zero, and the two mixed first-order polynomials are linear in their respective actual motion vectors; hence each HH second-order consistency condition for a fixed LL scalar is bilinear in X,Y. The preceding vanishing on each effective kernel proves it factors THROUGH the two effective scalar quotient lines, without any generic kernel-placement hypothesis. On the particular single-designated mark families of the preceding source both effective scalars are nonzero multiples of those chosen actual scalar motions on the generic open, and its exact full compatibility is the product-Cauchy coefficient. Therefore after harmless nonzero source normalizations the full all-mark compatibility depends only on X_eff,Y_eff, with that same bracket of shared vertex products. Adding arbitrary motions in these effective kernels leaves the entire leading curve-only compatibility IDENTICAL. This conclusion covers the occupied HH cases via the actual derivative identity, not an omitted-column argument.

If both sides ineffective, (2) and its symmetric formula make R=(z−ω)V(z), so the exact HH second-order polynomial contribution becomes

    F_ij^(2)(z)=(z−ω) U(z) V(z).                            (3)

## 3. Ineffective transverse detector at an occupied LH or HL cell

Take LH owner e=(u,j) with root τ. For a fixed LL target v, use any ineffective Y. The leading true full-W tangent evaluation polynomial at the moved owner e includes its own B motion contribution from F_uv^(0). Thus after cancelling the actual curve-arm structure the polynomial to be evaluated on its transverse W tangent is exactly

    G_e(z) = E(z)(z−ω) [Y_e D(z)−V(z)].                    (4)

Let R_e=Y_e D−V. Because V interpolation gives V(τ)=Y_e D(τ), this lies in H_q(D(0)) and has root τ. Conversely every polynomial R_e in that nodal degree-q space with R_e(τ)=0 is attainable by taking V=−R_e and Y_e=0 (D(τ)≠0 since v low col distinct from j), then choosing actual motion values from the interpolation prescription at every high-col root. Thus (4) ranges over precisely the genuine subspace of H_M with divisor E(z)(z−τ)(z−ω) (degree p+2), with its nodal constant/top relation. It has dimension q−1. At the physical owner this divisor enforces value and curve derivative; it also annihilates the extra genuine curve label v(ω).

Assume ω nonzero and distinct from row roots (a generic monomial condition). In the useful no-LL-owner graph, the low target col v shares no mark with low row u, so varying its nonzero label product K_v allows ω=γ/(H_uK_v) to range freely while row roots and the physical W owner tangent are fixed. Since the genuine curve spans W, rank of the span of the full physical W tangent at τ, the other p−1 genuine row labels, and v(ω) is generically

    min(M,w+1+(p−1)+1)=min(M,w+p+1).

The constraints already defining (4) have dimension p+2 on the same open (distinct true roots + Hermite at owner, with fewer than M roots when q≥2; they can be completed to a full nodal Hermite basis). Taking their annihilator shows that evaluating the C actual transverse owner directions on (4) has rank

    min(M,w+p+1)−(p+2) = min(C,q−1).

This is a genuine local surjectivity statement when q≥C+1, using physical tangent and independently variable true curve labels, not a presumed generic hyperplane. Conditional on the actual generic rank-open, arbitrary C detector coefficients for that particular owner on the single LL scalar c_uv are realizable in the ineffective Y motion variables; for different v the motions are independent. The HL statement uses p≥C+1 with roles transposed. Shared high-col variables across owners still require joint treatment.

Equivalent kernel check: before imposing ineffectiveness the map Y→G_e has kernel the constant velocities (move the entire col into v). Indeed those give G_e=0 by exact uniqueness of interpolation, and the q other marks yield a basis of the degree-q Hermite correction space. L_eff(1)=0 since Σ D(t_f)/Q'(t_f)=1 and partial fractions at zero give Σ D(t_f)/(t_f Q'(t_f))=K_v/K_j. Dividing G_e by E gives a polynomial R̃, and in the gauge Y_e=0 exact partial fractions give

    Y_eff = −(γ/K_j)(1−η)/η · R̃(ω)/Q(ω),
    η=γ/(H_uK_j), ω=γ/(H_uK_v),

whenever Q(ω)≠0. This follows by decomposing (t−K_j/K_v)/(t(t−ω)) into simple fractions at 0,ω and using R̃(0)/Q(0)=η times its leading coefficient. Thus the lost one dimension is exactly an additional genuine curve-root annihilation at ω, not an assumed generic condition, in agreement with (4).

## 4. HH owner true transverse polynomial when BOTH motions ineffective

For an actual HH owner e at root τ, with actual A/B scalar motions X_e,Y_e toward (u,v), substitute (2),(3) into the full physical W tangent equation at the moved owner. Its mixed-order polynomial to be evaluated on each transverse W tangent vector is exactly

    (z−ω) [U(z)−X_e E(z)] [V(z)−Y_e D(z)].                 (5)

Both bracket factors vanish at τ by the actual interpolation values and belong to their degree-p and degree-q nodal spaces. Their choices are independent for fixed (i,u) and (j,v). Formula (5) includes the actual XY owner term and is valid even if both motions are nonzero; it is not a projection of an arbitrary vector onto W. It may be useful for the remaining HH detector construction.

For an LL owner which has neither coordinate changed, its baseline transverse row still evaluates its local F_uv scalar; this note does not repair its remaining C−1 directions. Nor does it prove the joint global rank of the detector families using shared X/Y across marks.

The exact compatibility-invariance theorem of §2 is the main advance: all ineffective motion directions can be optimized for transverse detectors without altering the already established full curve-only compatibility matrix. The physical full AOP critical proof still needs the joint LH/HL/HH/LL detector rank and any necessary connected graph/arithmetic gates. No full AOP or Lean assertion.