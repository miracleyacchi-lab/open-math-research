# Same-peak actual raw record and joint linear-form density: abstract rational transfer

Mathematical design, not formal acceptance. Needed by QR-SHARED-OVERLAP-POLYNOMIAL-COUNT.md and QR-B1-DOMAIN-POLYNOMIAL-COUNT-RANKTWO.md. Exact native wrapper extraction pending. Route preserving SAME raw record B(u), kernel N(u), and every extra owner condition, instead of discarding them in PaperEnlargedCellInput0259.

## 1. Actual radial kernel basis chart transfer

Given actual broad all-q seed: for every nonzero q on R×E choose polynomial *physical* row matrix P(u) (frozen private dx/dy coefficients; shared rows literal physical x_i⊗y_j), actual u0 with radial rank r, actual basis N0 of the radial kernel E, so q(P(u0)N0)≠0. Each P row annihilates original raw K_i(u) for all u and all its true owners (including both for shared row).

Choose r×r nonzero column pivot of actual radial r×ab row matrix at u0. Usual solved kernel basis Nchart(u) has identity on free E coordinates and entries rational in original factor coordinates, common denominator det(pivot). At u0 it spans exactly same kernel as N0, so N0=Nchart(u0)S for some invertible E×E scalar S fixed once. Set N(u)=Nchart(u)S. On nonzero-pivot open this is actual kernel basis; no arbitrary independent quotient coordinates. Then q(P(u)N(u)) rational, nonzero at u0; clearing powers det(pivot) gives nonzero polynomial raw test qraw(u). Include pivot determinant itself in that test so selected evaluations remain valid. If q chosen as nonzero coefficient of joint polynomial in λ variables, same linear coefficient argument chooses one such qraw. Add any extra finite nonzero raw tests (genuine full-factor independence, radial and two-label restrictions, low-rank2 avoidance from companion note).

Original raw rank peak uses nonempty open of u and auxiliary kernel coordinate parameters F, with constant dimension: generic maximal raw linear equation rank μ, actual F in kernel of linear operator. Rational coordinates of F are free over one nonempty base pivot chart. Any nonzero raw polynomial in u can be imposed with peak and finite same-layer tests by product of appropriate chart numerators after pullback (not product of unrelated marginal subspace conditions). Need exact existing high_raw_test_hit2135 + paper_actual_kernel_test_product1550 / paper_cell_open_on_actual_peak0254 to formalize this. Conceptually keeps P,N, u and F on same original raw domain. Since P annihilates both owners' raw K at EVERY evaluation, at final u projected P(u)N(u) annihilates both K_i in actual basis coordinates.

## 2. Joint λ density at fixed physical u (algebraic, no analytic IFT)

Input at fixed actual u: with actual N(u), original kernel parameters F vary within constant-rank kernel coordinate chart. Z(F) enlarged p-dimensional form span has rational normalized graph frame, and normalized Plücker vector z(F)=(det frame minors) indexed by Q=(Fin p→Fin E). Fix chart and F0 with one z_s0=1 identically on chart (choose invertible p-coordinate minor). Assume true first-order matrix of z(F) has rank≥Dλ at F0. This is actual original (48) lower movement; must be proved or consumed, not assumed from dimension alone.

Because dz_s0=0, choose Dλ linear forms λ_h^0 with λ_h^0 z(F0)=0 and linear map
   v ↦ (λ_h^0 dz(v))_h
onto C^Dλ. Indeed pick D independent derivative vectors in coordinate hyperplane s0=0; choose dual rows; adjust each by adding coefficient at s0 to annihilate z(F0), not changing derivative. Works D=0 by empty family.

For ANY prescribed λ slope β (all λ coordinate entries), choose actual kernel-coordinate tangent v solving
  (λ_h^0 dz(v))_h = -(β_h z(F0))_h.
Use rational affine curve F(T)=F0+Tv in free chart coordinates, so lies on original fixed-u kernel family for every parameter in nonzero denominator/rank open. Its frame z(T) rational regular at0 with z_s0=1. For s≠s0 set
  λ_h(T)_s=λ_h^0_s+T β_h_s;
  λ_h(T)_s0 = -Σ_(s≠s0) λ_h(T)_s z(T)_s.
Now λ_h(T) z(T)=0 exactly. At0 λ=λ0. Modulo T²,
  coefficient at s0 = -Σ_(s≠s0) [β_s z_s(F0)+λ0_s dz(v)_s]
                     = β_s0
by chosen solve and dz_s0=0. Thus actual rational λ curves for all prescribed slopes through one common λ0, while actual enlarged Z changes within same original peak/open. For any nonzero polynomial in λ, lowest nonzero homogeneous Taylor term about λ0 (translation preserves polynomial nonzero) evaluates nonzero at some slope β over infinite field C. Substitute corresponding curve; this first nonzero coefficient survives, so polynomial not identically zero. Exclude finitely many parameter roots numerator and common denominators plus actual test opens nonzero at0. Obtain one actual new F, λ with polynomial nonzero.

This reproduces V24 §7.13/7.58 joint λ selection with purely algebraic rational first-coefficient lemma. Floor's accepted FBRationalCurveDensityV4 rational_curves_dense (exact FQN to confirm) can supply final density. Only new algebraic identity is one normalized pivot coefficient as above.

## 3. Combining with fixed output record

Given nonzero polynomial q on joint (A,λ), expand in λ coefficients; some coefficient q0(A) nonzero. Use §1 to choose physical raw u with q0(A(u))≠0 and required actual peak/subset/raw tests. For this SAME fixed u record A(u)=P(u)N(u) constant while varying only actual original kernel coordinates F. On original peak, Z(F) p-dim, owner intersections g-dim uniform, pair-terminal/rank caps and U_i dimensions/relation conditions open rational rank constraints; choose F0 admitting true movement ≥D and all these tests at same u, retain on rational curve by nonvanishing at0. Then q(A(u),·) nonzero; §2 chooses F,λ where q(A(u),λ)≠0. This is exactly joint all-polynomial same-peak incidence hypothesis of counting lemmas. No independent λ density inferred from separate raw density; actual fiber movement needed.

Actual profile parameters μ,p0,w,p,all subset ranks fixed by same generic rational open; choose before q (finite maxima across irreducible original rational domain). This requires actual original kernel data and rank-constant chart; avoid changing to different F layer when selecting q. Relation lift for (49) takes derivatives in raw factors with these chart choices and records F coordinates; separate.

## 4. Formal obligations and current status

Original actual raw functions and old peak theorem exist; exact theorem paper_actual_peak_kernel_test_48_0031 consumed by Proof38 AnyReal.lean and provides common all-kernel-test flags, actual u,N,F,M,R0 and D-bound dimension. Need exact theorem output preserving row matrices and true λ motion, likely paper_cell_open_on_actual_peak0254, plus raw kernel and graph formulas. If old theorem already provides §3 directly, use exact original type, not alternate proof. If only abstract existential losing raw physical labels, preserve original row matrix proof by rebuilding wrapper with §1–3 and same original low-level helpers. Present note mathematics only; actual generic first-order lower rank≥D on rational chart and all-q original physical local bank not proved by this note.

Do not count candidate row, exact arithmetic scan or abstract counting lemma as FA closure until physical record, same-profile joint bounds (49),(50), exact scalar exclusion and GridSpan integrated.
