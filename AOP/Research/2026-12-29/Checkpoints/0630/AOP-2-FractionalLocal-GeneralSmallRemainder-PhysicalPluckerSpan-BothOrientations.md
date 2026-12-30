# Fractional local beyond first-axis bound: actual Plücker-spanning plane families, both small-remainder orientations

30 December 2026 JST. PAPER theorem, no Lean. This extends the previously audited all-q local p=mk+1 theorem and arbitrary-plane coefficient-surjectivity theorem. Let a,k,C be vector dimensions, k≥2, and p genuine own full tangents with k≤p≤C. Add q simple AC radials times the full middle B (dim k). Put

    p=mk+ρ, 1≤ρ<k, e=k−ρ, N=C−p,
    m≥1, E=(a−1)(k−1)−(p−1)≥0.

Use the previously proved exact own cyclic full-event schedule, t=floor(E/(k−1)), F=floor(pt/k), advance counts t_i, residual dimensions d_i=E−t_i(k−1)≤2k−3, D=Σ d_i, h=# {i:d_i>0}. Define

    q_- = floor((D+Ne)/k),  q_+ = ceil((D+Ne)/k),  t0=2h.

We prove generic local expected dimension min(akC,p(a+k+C−2)+kq) for ALL q under EITHER exact sufficient gate below:

DUAL small normal remainder:
    m≥ρ, a−m≥ρ+2,
    t0≤q_-≤q_+≤N,
    (N−q_+)e≥t0 ρ.                                (DG)

PRIMAL small output remainder:
    a−m≥e+1, q_-≥t0, (q_-−t0) ρ≥D.               (PG)

If e=1, the last inequality in (PG) is unnecessary. The earlier ρ=1 theorem without the dual last inequality also remains valid. These are genuine arbitrary-denominator local rank statements near integer slopes, not all fractional ratios.

## 1. Reused actual full-stage decomposition

Use independent last owner labels z_i=e_i, i≤p. Write conormal columns T_i∈Q=ann{x_j⊗y_j:j≤p}, dim ak−p. Own columns additionally annihilate x_i⊗B+A⊗y_i; exact initial own dimension E via projected pure-rank count. Use previous true k-owner full events: at each event common actual A probe x, k−1 literal last-coefficient rows supported on k distinct own columns, full-support 1D kernel equivalent to all individual owner outputs zero by ∩ y_i^⊥=0. Every event contributes k(k−1) independent rows. Balanced cyclic chunk schedule F events leaves d_i as above; q_own=(k−1)F. For any fixed independent x^1,x^2∈A, actual evaluation on each remaining own column at both vectors is injective on the generic own/previous-cycle tuple, proving by projecting additionally along their span (see preceding physical proofs). These are nonempty opens in original freely chosen own x,y and cycle-x variables. For final q_f≥t0 choose first t0 rows in disjoint pairs for nonzero own columns, assign x^1,x^2 and own coefficients 1 only on that owner; other rows use x^1 and own coefficient zero. Thus the true own residual image S⊂C^(q_f)⊗B* is a fixed actual D-dimensional subspace supported on first t0 rows. Neither the exterior annihilator probes nor actual exterior coefficients affect S.

For an m-plane H⊂A* annihilating x^1,x^2, and ℓ∉H with ℓ(x^1),ℓ(x^2) both nonzero, actual Eval on H⊗B* has rank mk at a generic pivot chart, cokernel dim ρ. Let M_{H,ℓ}:B*→C^ρ be its quotient ℓ-eval. If rank ρ, an unowned last column can be reduced by w=a−m−1 TRUE single-column probes with A factors basis Ann(H+<ℓ>), leaving precisely

    T_j = T_H(v)+ℓ⊗v, v∈L(H,ℓ)=ker M_{H,ℓ}, dim L=e.

Its own H-part T_H(v) is uniquely solved by pivot elimination, hence its actual output at x^α is ℓ(x^α)v. The w probes have wk independent rows since ak−p−e=kw. Choose any such chart separately for each exterior label; total q_base=(k−1)F+Nw full independent probes yields residual dimension D+Ne. Free literal C coefficients of final probes, divided by the nonzero actual ℓ(x^α), realize an arbitrary matrix U (size q_f×N) of exterior weights in this SAME actual stack.

## 2. Elementary Plücker-span rank transfer (critical distinction)

Suppose a fixed actual physical own tuple admits a finite collection of d0-dimensional plane choices P_α⊂V whose top exterior-power lines span ∧^(d0)V. Then for every 0≤j≤d0 the union of the subspaces ∧^j P_α spans ∧^j V. Indeed contract the spanning top wedges against all choices of d0−j covectors; contractions of a top wedge of P lie in ∧^j P, and contracting all coordinate top basis wedges spans every coordinate j-wedge in V.

If an abstract rank model chooses arbitrary d0-planes independently for multiple labels, and a maximal-rank minor is witnessed using j_i≤d0 rows (or columns) from each chosen plane, with a fixed linear map per label, that determinant is multilinear in the j_i-wedges of the chosen vectors. Under the displayed full Plücker-span property, replace the wedge at each label in turn by a wedge from one ACTUAL selectable plane preserving nonzero determinant: if every such wedge gave zero, their spanning property would force the previously nonzero evaluation to vanish. Wedges within each plane are spanned by decomposable wedges, so the replacement can use actual j_i vectors in that plane. These vectors are row/column combinations of the full literal space, so the original full matrix has at least that rank. All labels can independently choose their charts. No assertion of Grassmannian dominance, arbitrary plane choices, or generic joint planes has been made. This transfer only uses a linear spanning condition in exterior powers.

## 3. DUAL: physical full ∧^ρ B normal-span family when m≥ρ,a−m≥ρ+2

Choose A coordinates a_i and B basis b_t. Fix x^1=a_(m+ρ+1), x^2=a_(m+ρ+2), and

    H(s)=span(a_u^*+s_u a_(m+u)^* for 1≤u≤ρ,
              a_i^* for ρ<i≤m),
    ℓ=Σ_{u=1}^ρ a_(m+u)^* + a_(m+ρ+1)^*+a_(m+ρ+2)^*.

All these H annihilate both test vectors, and ℓ evaluates 1 on both. Use literal p=mk+ρ physical own witness: mk pivots indexed (i,t), y_(i,t)=b_t, x_(i,t)=a_i+λ_t a_(m+i) if i≤ρ and x_(i,t)=a_i otherwise. Additional owners indexed u≤ρ have x'_u=a_(m+u), y'_u=Σ_t b_t. λ_t pairwise distinct nonzero. All distinct physical last labels as before. At H(s), pivot Eval diagonal entries 1+s_u λ_t in variable rows, 1 in fixed rows. Subtract from additional row u pivot (u,t) with coefficients s_u/(1+s_u λ_t); literal normal row on ℓ⊗B* becomes

    n_u(s)_t = 1/(1+s_u λ_t).

Thus the annihilator normal plane P(s)=L(H(s),ℓ)^⊥⊂B is row span of those ρ covectors. For any ρ distinct coordinate indices J={j_1,...,j_ρ}, take s_u→−1/λ_(j_u) independently, normalizing row u by 1+s_u λ_(j_u). Each normalized row tends exactly b_(j_u), since distinct λ ensure every other denominator stays nonzero. Their wedge tends the corresponding coordinate basis wedge. For all binom(k,ρ) subsets choose finite nearby values avoiding every denominator, so top wedge lines have a nonzero full spanning determinant (continuity at the normalized limits). Each actual pivot Eval and literal ρ-normal rank are nonzero simultaneously at these fixed parameter values. The original physical own tuple therefore has a NONEMPTY OPEN where the same exact finite family of H(s),ℓ has all required ranks and full ∧^ρ B span, by rational pivot-chart minors. Intersect with the previous own-cycle and two-shared-evaluation rank opens in the common original parameter product; the coordinate witness itself need not be generic for own residual S. After fixing that generic actual tuple, any exterior label may choose independently from these finitely many genuine normal chart planes.

## 4. DUAL: arbitrary-normal model then exact Plücker transfer on actual Gale restrictions

Fix q_f∈[t0,N] and d=N−q_f. As in the unit-numerator theorem, choose arbitrary invertible [G,R] of size N with G d columns and R q_f columns, and U[G,R]=[0,I]. Then actual kernel equation s+U v=0 parameterizes v=G w−R s by W=(C^d⊗B*)⊕S of dimension kd+D. Only first t0 columns of R occur on S. Exterior normal constraints become row blocks in W* obtained by restricting Γ_j⊗P_j, where Γ_j row of [G,−R_first t0], P_j actual normal plane in B of dim ρ. The Γ matrix can be any N×(d+t0) full-column-rank matrix.

First fix generic such Γ, and examine the model with entire B instead of P_j. For subset J of s labels, let V_J be its row span restricted to W*. If s≤d, first d coordinates (G part) of Γ rows are generically independent, giving dim V_J=sk already on the full Gale summand. If d<s<d+t0, first d coordinates span, hence dim V_J≥kd. If s≥d+t0, whole Γ span is full, so V_J=W*. Under d e≥t0 ρ, in the middle range kd=dρ+d e≥(d+t0)ρ≥sρ. In all ranges

    dim V_J≥min(sρ,kd+D).

Rado's repeated-subspace independent representative theorem (exact min formula, proved in prior arbitrary-plane source) therefore supplies maximal rank min(Nρ,kd+D) using ρ free normal vectors per label (or a plane containing the selected independent restriction vectors). There is a nonzero determinant using j_i≤ρ rows per label. Now apply the elementary exterior-power transfer of §2 at this fixed Γ, using the FULL actual normal Plücker span of §3. It selects literal P_j from the actual family independently, and combinations of their rows, preserving the determinant. Thus original actual normal constraints have that maximum rank. Γ stays full-column-rank since it was fixed generic before replacement; complete to [G,R] to choose the actual C weights U. Exact kernel dimension is max(0,kd+D−Nρ)=max(0,D+Ne−kq_f).

This argument also includes zero d or q_f=N when compatible with d e≥t0ρ (forcing no own residual, h=0), interpreted literally. For general t0>0 and d=0 use only the separate rho1 result if applicable, not this gate. By (DG), both q_f=q_-,q_+ obey the hypotheses (d is smallest at q_+). Therefore both critical q values after q_base attain true expected rank.

## 5. PRIMAL: physical full ∧^e B* output-plane span with a−m≥e+1, no m≥ρ gate

Fix H=span(a_1^*,...,a_m^*), A0=Ann(H), dimension a−m. Choose fixed independent x^1,x^2 in A0. Select k vectors w_t∈A0 generic so that every e+1 distinct w_t independent and x^1,x^2 lie outside the span of every e-subset; such choices are nonempty opens since dim A0≥e+1 (for fixed independent x^1,x^2, all subset ranks can be arranged generically). Fix a ρ×k full-row-rank matrix Y with kernel K of dimension e whose projection onto every e coordinate subset is invertible (e.g. choose a Vandermonde basis of K and any annihilator basis Y; each row Y nonzero). Literal own witness mk pivots with y_(i,t)=b_t and x_(i,t)=a_i if i<m, x_(m,t)=a_m−w_t. Extra owners u≤ρ: x'_u=a_m and y'_u=Σ_t Y_(u,t)b_t. All genuine nonzero pure factors and independent last owner labels. The H pivot Eval is identity. For any ℓ∈A0^* represented by the complementary A* covectors, subtract from additional row u the pivot (m,t) with coefficient Y_(u,t); the induced quotient ℓ-map is exactly

    M(ℓ)=Y diag(ℓ(w_t)),
    L(ℓ)=ker M(ℓ)=diag(1/ℓ(w_t)) K

when all ℓ(w_t)≠0. Now for any e-subset J, choose ℓ0 annihilating w_t for t∈J, not annihilating any w_t outside J nor x^1,x^2. This is possible by the generic span conditions; the finitely many forbidden hyperplanes are proper in Ann(span w_J). Choose ℓ1 nonzero on every w_t. Then ℓ=ℓ0+εℓ1 has all required nonzero evaluations for nearby nonzero ε. The top wedge of L(ℓ) has coordinate coefficient on an e-subset I equal to the fixed nonzero Plücker coordinate K_I times ∏_{t∈I}1/ℓ(w_t). After multiplying by ε^e, the J coefficient has nonzero limit (K_J times inverse nonzero factors), every other coordinate tends zero because |I∩J|<e. Choose finite near-limit ℓ for every J, giving a nonzero full spanning determinant of ∧^e B*. Each chart retains true pivot rank, M rank ρ, and ℓ(x^α) nonzero. Hence same fixed finite chart collection gives full actual output Plücker span on a nonempty rank open in the original own tuple. Intersect with the previous own-cycle and shared evaluation rank opens at that fixed x^1,x^2. This does not require m≥ρ, or arbitrary M, or the special witness to be generic for own residual S. For each exterior label independently choose any of these charts, realizing actual output plane through its annihilator probes, while normalizing final last weights by actual nonzero ℓ(x^α).

## 6. PRIMAL: arbitrary-output model then exact Plücker transfer

Fix q_f≥t0 and work in the quotient by fixed actual S of C^(q_f)⊗B*, dimension q_fk−D. Choose generic exterior weights u_j∈C^(q_f), independently. In the model of arbitrary output e-planes L_j, the quotient span of the full u_j⊗B* fibers over s labels has rank sk if s≤q_f−t0 (transverse to support of S), at least sk−D if q_f−t0<s<q_f, and whole quotient if s≥q_f. Under (q_f−t0)ρ≥D, in the middle range sk−D≥s e, so Rado repeated-subspace formula gives maximal rank min(Ne,q_fk−D) with arbitrary e-planes. Keeping u_j fixed, choose an independent rank minor with at most e vectors per exterior label and replace each selected wedge by a wedge from a true selectable output plane (§2, §5). This preserves rank in the quotient by S; full literal image is S plus those genuine actual u_j⊗L_j. Since C coefficients independently realize those u_j by dividing by the actual ℓ(x^α), exact physical completion holds. If e=1, a simpler proof needs no Rado margin: the actual selectable line vectors span B* by §5; u arbitrary, so the union of true u⊗line pure vectors spans the entire ambient and hence quotient by S. Select min(N,q_fk−D) independent choices in that quotient, actual independently free u and selectable line per label. This proves the asserted e=1 improvement. In all cases exact kernel dimension max(0,D+Ne−kq_f). Under (PG), both q_-,q_+ obey the gates.

## 7. Critical external q, all-q local theorem, global scope

The base stages have independent probes q_base with k independent rows per probe, leaving D+Ne. Thus q_base+q_- and q_base+q_+ are literal adjacent critical external counts, proved by §4 or §6. Any smaller q is obtained by a subset of the independent lower witness, any larger by extending the full upper witness; this proves expected local rank at every q. At global r=(b/k)p with k|b and these exact local gates, all middle blocks have the same sign and actual uniform gluing gives global expected rank at this r. Add the options to the previous same-sign DP if useful. For fixed arbitrary a,m, these gates cover unbounded k with fixed small normal remainder ρ≤min(m,a−m−2) or fixed small output remainder e≤a−m−1 (with width N sufficiently large); moving near both integer sides. They do not establish all fractional residues ρ proportional to k or all integer widths; those remain genuine proof obligations.
