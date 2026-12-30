# Actual paired-polynomial companion realization: raw pole freedom even near c=2K

30 December 2026 JST. Structural advance toward density α≈1/2 (λ≈1), where prior quotient Grassmann stack condition (L−1)K≤A f becomes too strong as f=c−2K shrinks. We show arbitrary RAW right pole maps can still be realized, via a matrix polynomial transfer function. Some selected scalar X rows can be prescribed jointly. This is NOT joint freedom of ALL scalar X with raw M, and no new full tangent interval asserted from this lemma alone.

## 1. Exact companion data as true right scalar rows

Retain paired short polynomials G_j(t)=(t−λ_j)^{d+1}e_j+f_j (j≤K) in ambient right C^c, c=2K+f, d≥0, f≥0, K>0. Let w=K+f, A=d+2, assign w coordinate degrees
    ℓ_j=2d+3=2A−1 for j≤K,
    ℓ_j=d+2=A for j>K.
Total sum r=K(2d+3)+f(d+2)=A c−K. Choose a w×w matrix polynomial P(t) with diagonal entries monic of degree ℓ_i and off-diagonal P_{ij} of degree strictly less than min(ℓ_i,ℓ_j). Thus its column-specific leading vectors are coordinate e_j and the same row-specific leading property holds. det P monic degree r: the diagonal product has that leading degree, every other determinant term lower in at least one column. Require simple roots t_1,...,t_r, all finite; this is nonempty open (diagonal scalar polys with disjoint simple roots). At each t_i choose a nonzero left null row b'_i=(X_i,Y_i) ∈ C^K⊕C^f of P(t_i). Simple determinant root implies rank w−1 and unique left null line, as adjugate derivative would otherwise vanish.

Use these literal X,Y scalars in the true paired-polynomial right primal row
    b_i=(X_{i,j}, −(t_i−λ_j)^{d+1} X_{i,j}) on each pair j, and Y_i on leftover F.
It is nonzero and annihilates all G_j(t_i). Actual divided E_i columns remain the same exact
    X_{ij}[(t−λ_j)^{d+1}−(t_i−λ_j)^{d+1}]/(t−t_i).
No independent coefficient assumption added.

Claim the square actual row evaluation/Krylov stack
    C_full = [D^q X_j (0≤q≤ℓ_j−1, j≤K), D^qY_l (0≤q≤ℓ_{K+l}−1,l≤f)]
is invertible, D=diag(t_i). Equivalently a vector polynomial v(t)∈C^w with component degrees deg v_j<ℓ_j vanishing under all b'_i at t_i is zero. Proof: at each root, b'_i v(t_i)=0 iff v(t_i)∈im P(t_i); adj(P)(t_i) v(t_i)=0 follows. Thus P^{-1}v=adj(P)v/det(P) has no finite poles at its simple roots and is polynomial u(t), so v=P u. If u≠0 choose maximum M=max_j(ℓ_j+deg u_j) over nonzero components. The top coefficient of P u at degree M includes distinct coordinate leading vectors e_j times nonzero leading coeffs of all attaining indices; no lower coefficient of any column can contribute degree M, since its degree<ℓ_j. Hence for one attaining j, (P u)_j has degree M≥ℓ_j, contradicting v component cap. This proves C_full invertible.

Consequently the actual degree≤d+1 interpolation matrix of the physical right side is full row rank r, as its columns span exactly the C_full stack (e/p_j f pair polynomials span scalar degrees0..2d+2, Y degrees0..d+1). Its exact kernel is the K short G_j, lower degree≤d injective, and actual B full row since no nonzero constant kernel. The actual lower interpolation image is exactly the stack lacking each coordinate's FINAL shift ℓ_i−1. Thus the genuine quotient Z0 dimension w can be normalized uniquely by killing all earlier shifts and sending D^{ℓ_i−1} X_i/Y_i coordinate column to e_i. This quotient is the actual one in the high moment formula.

## 2. Exact transfer function

For a pole ζ not a physical t_i and index j≤K, consider vector polynomial
    v(t) = [P(t) P(ζ)^−1 e_j − e_j]/(t−ζ).
It is polynomial (numerator zero at ζ). By the ROW-specific degree constraint, component i has degree≤ℓ_i−1, and its coefficient in degree ℓ_i−1 is (P(ζ)^−1)_{ij} (diagonal leading coefficient1, all other row coefficients lower). At each actual root, b'_i P(t_i)=0, so
    b'_i v(t_i) = − X_{ij}/(t_i−ζ).
Applying normalized quotient Z0 (earlier shifts vanish, final shifts map to e_i) gives
    M_ζ := Z0 diag(1/(t_i−ζ)) X
          = − P(ζ)^−1 restricted to first K coordinate columns.
This is exact raw high moment map, same sign convention as direct divided-difference definition. No generic assumption on X/M used.

For L distinct poles ζ_l and L≤m_min=min_i ℓ_i (A if f>0, 2A−1 if f=0), we may prescribe arbitrary P(ζ_l) values independently: subtract fixed diagonal leading monomials; every matrix entry has allowed polynomial degree at least m_min−1, so L scalar evaluation map onto. Choose invertible P(ζ_l). Their inverse first K columns can be ANY generic full-column-rank w×K matrices, because extend each prescribed independent columns to an invertible w×w matrix and invert. The simple determinant root open and pole avoidance meet generic such prescriptions: full coefficient space affine, evaluation map surjective, diagonal P with simple roots avoiding poles is nonempty open witness. Thus generic arbitrary L raw M_l realized on actual true paired-poly physical interpolation, WITHOUT (L−1)K≤A f. This is joint freedom of the M_l themselves, not independence from all actual X rows.

## 3. Joint selected actual (X,Y) rows and poles

Fix s selected distinct physical nodes t_i off all poles and prescribe their left null rows b'_i=(X_i,Y_i) generic nonzero, with
    s ≤ w(m_min−L).
If upper bound zero, only empty selection. Claim these selected row tuples and generic arbitrary pole matrices can be prescribed jointly on an open.

After fixed P(ζ_l), every entry can still vary by ∏_l(t−ζ_l) times arbitrary polynomial of degree≤m_min−L−1 below its leading cap. To impose b'_i P(t_i)=0, solve independently per column by these free coefficients: evaluation map from w-tuples of degree≤m_min−L−1 polys to s scalar values using b'_i and t_i is full row rank generically. Concrete witness for this map: assign selected b'_i to coordinate basis rows with at most m_min−L distinct nodes per coordinate; per-coordinate Vandermonde. Pole factor nonzero at selected nodes. Thus for all desired pole values and every selected b'_i,t_i in that rank-open, linear equations solvable in P coefficients with constant-rank affine fibers. The total incidence is irreducible over these generic base choices (vector bundle affine solution charts). Its simple det open nonempty: same coordinate b'_i witness, choose diagonal P monic with those selected roots on its corresponding diagonal (count≤m_min−L≤ℓ_j), other roots simple and mutually distinct avoiding all selected nodes/poles; its pole values actual generic base point for nonemptiness (not arbitrary fixed values at this witness). By irreducibility and dominance, generic pole prescriptions/selected b'_i,t_i admit simple det roots in fiber. At selected roots the actual left null line indeed the prescribed row, no synthetic replacement. Therefore selected scalar X,Y rows genuinely arbitrary jointly with all L generic raw M_l on a nonempty common parameter open. This allows witness of any nonempty rank-open condition on those selected tuples (plus independent physical left variables) and M_l, then release, but NOT arbitrary exact closed row assignments outside that open.

## 4. Triangular refinement preserving more selected X rows

If f>0 and L≤A, take
    P(t)=[ P_X(t)      0
            C(t)     P_Y(t) ],
where P_X monic matrix degree 2A−1 with scalar leading I, P_Y monic matrix degree A leading I, C entries degree<A (row-specific bound preserved). det P product; choose P_Y diagonal simple-root fixed generic avoiding all poles and selected nodes; choose P_X det simple and disjoint from all P_Y roots. Inverse first K columns
    [P_X^-1 ; −P_Y^-1 C P_X^-1].
Thus one can prescribe arbitrary generic M_l with top K×K block invertible (generic full-column maps): choose P_X(ζ_l) inverses for desired top (including overall minus sign); choose C(ζ_l) freely to match desired bottom via fixed invertible P_Y(ζ_l). All possible by L≤A. At selected roots of P_X, P_Y invertible, so actual left null row has form (X_i,0). X_i arbitrary generic independent row constraints, and available interpolation residual degree on P_X is now 2A−2−L. Therefore up to
    s ≤ K(2A−1−L)
selected physical X rows (with Y=0) can be chosen jointly with arbitrary generic raw M_l by previous Vandermonde+affine-fiber argument using P_X alone. Choose diagonal P_X simple disjoint roots witness for nonempty open. Remaining physical rows automatically true null rows. Fixing C prescribed values doesn't affect det/simple rank. This is potentially stronger than min-degree capacity in §3 when f small. When f=0, §3 already has this bound.

## 5. Exact limitations and next use

The previous global mixed-degree proofs used special scalar X supports on the SAME tiny low reserve U_1⊕...⊕U_n across ALL low labels, so all low source residuals share common coordinate R. At such special global supports the actual C_full stack cannot be invertible once many labels lie on that tiny space. Earlier quotient Grassmann joint dominance could RELEASE all such X because it realized arbitrary raw M independently with generic ALL X. The present companion construction instead fixes pole matrices while allowing only selected scalar row prescriptions under explicit capacities; it cannot be substituted for that global arbitrary-X assumption without new rank argument. In particular no previous continuous interval has been extended just by replacing its stack gate with L≤A.

Potential next route: allow generic differing low source residuals, solve global moment rank first on full source space, and establish low/high scalar literal restrictions via Rado/projection estimates using selected physical rows and actual remaining coefficient freedoms. Or construct a controlled degeneration near sparse X supports with arbitrary pole limits using this transfer function. Those combined rank steps remain open. This lemma is exact physical raw pole freedom near λ=1 and partial selected row freedom, useful new structural alternative, not complete AOP proof.