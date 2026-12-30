# True transverse W evaluation after the curve-only rank theorem: local detector lemma and remaining joint issue

This records a new exact local detector property for multiple actual mark motions, plus a structural limitation of the one-designated-motion witness. It is not a full transverse rank proof.

Use the shared nodal pure curve and coordinate degree graph of AOP-Certificate-SharedNodalCurve-ActualCurveOnly-AllOccupied-ExactCriticalRank.md. Its true curve-only conormal after the established physical finite deformation has the expected codim; at coordinate baseline the LL coefficients c_uv are free and the second-order compatibility matrix T0 has expected rank. Let C=w−1 count actual transverse W tangent directions beyond the radial and curve derivative.

## 1. One-designated motion family cannot prove general transverse independence

In the preceding one-designated A/B deformation, all unselected row and col roots remain constraints on the corresponding matrix-polynomial entries at every finite ε. For low/low entries the root polynomial E_u D_v is fixed (repeated at an unchanged owner); for high/low entries A_i D_v is fixed, high row selected root excluded; for low/high E_u B_j fixed; for high/high A_i B_j fixed. If an occupied cell's owner is neither designated mover, its unchanged curve-derivative condition adds the duplicate root multiplicity. If it is a designated owner, one of its two root occurrences was removed and its moving derivative supplies extra coupling, not a fixed extra zero. In every case the fixed root product already has degree M−1 and hence defines a one-dimensional H_M polynomial space. Thus every matrix entry of any finite curve-only conormal in this special one-designated family lies in its prescribed fixed nodal polynomial line (possibly zero). At an UNSELECTED owner, whose A,B labels remain their coordinate vectors, the C transverse W evaluations consequently all restrict to multiples of the single scalar coefficient of that entry. Their rank is at most one, even for finite small nonzero ε.

This is a limitation of the particular motion family when C>1. It is not a mathematical defect theorem for generic actual points. Additional physical A/B motions (or another coordinate degree pattern) are required before a complete full-W proof can be attempted. Their introduction can preserve the already attained nonzero curve-only minor by openness, but does not automatically prove the new transverse ranks.

## 2. Multiple actual col motions: exact local LH detector range

Consider a low-row/high-col owner e=(u,j), τ_e=t. Let E_u be its row polynomial of degree p, Q_j its high col of degree q+1, p+q=M−1. At this point the true W tangent has dimension w+1, includes the radial and v'(t), and has C additional independent physical directions modulo those two.

Allow independent actual B motions of EACH mark f in that high col j into the low cols v, with velocities Y_(f,v), keeping other motions as arbitrary parameters. For the coefficient of a fixed LL scalar c_uv in the first-order conormal, the contribution to F_uj(z) from any f≠e in col j is the negative Hermite interpolation polynomial of this value datum at τ_f:

    Y_(f,v) · [E_u D_v(z)(z−μ_uv)]_(z=τ_f).

All other col value data are zero, row roots E_u remain zero, and the genuine curve derivative datum at the occupied owner e is zero for this contribution, since f≠e does not move the owner's own B vector. Hence this contribution belongs to the q-dimensional space

    L_e = {P∈H_M : E_u(z)(z−t) divides P(z)}.

Indeed E_u already includes the owner root t once; the extra factor is the unchanged actual derivative condition. Degree of the divisor is p+1, and H_M imposes its one nontrivial nodal relation (all roots nonzero), giving dim M−p−1=q. The q other col-j marks f≠e are distinct from row roots, because the graph is simple and at (u,j) the only shared root is e. Their value evaluations form an isomorphism L_e→C^q: a polynomial in L_e also vanishing at these q roots has M roots with multiplicity, and is zero under the actual intermediate Hermite product gate H_u K_j≠γ. Thus the cardinal Hermite polynomials for f≠e form a basis of L_e.

The data factors E_u(τ_f) D_v(τ_f)(τ_f−μ_uv) are nonzero on a generic open: τ_f is in high col j, not low col v, and its row is not u (f≠e), so the radial factors are not fixed zero; the nodal extra-root equality μ_uv=τ_f is a nontrivial monomial condition on the edge parameters. Therefore for a fixed low target col v the freely variable q scalar motions Y_(f,v), f≠e, allow arbitrary first-order contribution polynomial in L_e for the variable c_uv. We may set this particular owner's motion zero for this local coefficient proof. There is no artificial arbitrary W vector introduced: L_e is the exact local Hermite solution space.

Now evaluate these polynomials on the C actual transverse W tangent directions of owner e. The resulting linear map L_e→C^C has generic rank min(C,q). Proof in primal terms: the annihilator defining L_e is the span of the p row radial W labels and the true curve derivative at e (dimension p+1). The true physical W tangent at e has dimension w+1. The remaining p−1 row labels are freely variable on a curve spanning W; for the fixed owner's label choose enough independent labels modulo its full true tangent, and hence their sum with the tangent has dimension min(M,w+p). This gives a nonempty rank-open on the actual row parameters. The quotient rank added by the transverse directions is min(M,w+p)−(p+1)=min(C,q), exactly the asserted evaluation rank. All other parameters may remain generic via intersection; no independence of arbitrary tangent subspaces is assumed.

In particular under q≥C, a fixed LH owner can realize arbitrary C detector coefficients for each c_uv by the actual mark B motion scalars at that v. Its first-order transverse equations are supported on its low row coefficient vector c_(u,*). The HL case is symmetric with p≥C and A motions toward low rows, giving column-wise detector forms. Multiple owners in one row belong distinct columns (simple graph); their Y motion variable groups are disjoint across those cols. Multiple owners in distinct low rows MAY share the same high column motion variables; their joint detector freedom is not automatically independent just because each individual map is surjective.

## 3. Exact capacity of the curve-only remaining coefficient space

For the main orientation h≤l,m≤k, the full normalized product-Cauchy compatibility T0 of the curve-only proof is generically maximum rank on every rectangular subset of its LL variables. Indeed, restricting to a rectangle is the same matrix theorem with those chosen low rows and low cols; if the new low-row count drops below h, the easy full-row-rank both-wide case applies. Its independent parameter witness can be pulled back through actual connected-graph product map; any unused vertex products may be filled to meet total equality, or solve the same nonzero power equation when none unused. Nonempty opens for all finitely many rectangular restrictions intersect in the common actual physical parameter space. This uses only exact previously proved matrix rank, not a generic subspace guess.

For hk≤lm, dim ker T0=lm−hk. For a union of s selected low rows and t selected low cols, the complement is a rectangle of dimension (l−s)(m−t). Therefore the projection of ker T0 to that union's coordinate space has exact dimension

    min(s m+t l−s t, lm−hk).

This is just rank-nullity using the rectangular restriction: dim ker T0 minus dim kernel supported on the complement. In particular it supplies the exact dual capacities for an abstract Rado selection of row- and col-supported detector forms. For example if each row demands ≤D_row abstract forms and each col ≤D_col, and m≥2D_row,l≥2D_col, the union's coordinate capacity is at least the sum of demands unless the total dual dimension is smaller (use union≥max(s m,t l)≥s D_row+t D_col). Thus whenever total demand≤dim ker T0, abstract independent forms exist. This is only a linear capacity theorem. It does NOT make the actual owner detector forms simultaneously freely selectable; that needs a shared-velocity rank argument.

## 4. Strip-detector witness before joint curve-only elimination (partial)

Suppose, additionally, no LL owner cells occur, so each low row has exactly p owners in high cols. Assume q≥C and choose d=pC distinct low-col indices, provided m≥d. Permit the extra actual B motions only toward those d low cols. For any fixed low row u its p owner detector blocks depend on distinct high-col motion groups, and per §2 each permits arbitrary C coefficient rows on its chosen d variables. Hence one can arrange a full d×d first-order detector matrix on {c_uv:v in chosen strip} for that row. The witness uses only actual col motions. Pull these individual rank-opens into the common motion parameter space: projection to each row's relevant variables is freely fillable, and their finite intersection is nonempty. Thus the entire first-order LH detector matrix can be made square full rank on the rectangular strip of l d LL coordinates, with no coefficients outside the strip, for actual shared Y variables. This resolves one specific common-velocity issue at the level of those standalone transverse leading equations. The symmetric statement holds for HL strip given p≥C.

However this witness does NOT by itself prove these detector equations independent of the full curve-only compatibility T0 at the SAME deformation. Primary B motions also induce nonzero transverse equations, and adding the new motions changes the genuine HH compatibility at the bilinear order. For example write extra strip motions as L Y1 and primary motions as Y0. The combined leading equations can have the exact block form

    detector = [L D1 + D0,S | D0,C],
    compatibility = [L T1 + T0,S | T0,C],

where D1 invertible on strip and T1 supported there, and C indicates the complementary columns. Eliminating the strip gives, as L→∞,

    T0,C − T1 D1^(-1) D0,C,

not merely T0,C. The correction term cannot be discarded from a true simultaneous rank proof. We have NOT established its rank. Analogous joint issues occur between row and col detectors, and with all occupied HH transverse directions. This explicitly precludes a false completion argument from abstract Rado capacities or the standalone strip witness.

No full Segre rank, arbitrary AOP, or Lean claim.