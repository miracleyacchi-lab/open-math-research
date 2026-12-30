# Actual a=3 unequal mixed Fourier: periodic arbitrary primitive spacing, tight-frame literal rank

30 December 2026 JST. This generalizes `AOP-2-A3-IntegerResidualSpacing-ActualAllLiteralFourierMixedRank.md` to any periodic primitive spacing within the exact independent-left pole budget. It treats ALL actual literal rows and both orientations. It is not the general arbitrary unequal case: the physical period and pole budget gates are explicit.

## 1. Scope

Keep the previous theorem's actual definitions and first hypotheses:
    b,c<=r<=2b,2c; p0=r-b=ku+h, u=2b-r, k>=1,0<h<u;
    q0=r-c, v=2c-r, kq0<v<(k+1)q0; Δ=v-kq0;
    q0=NΔ+R, N>=1,0<R<Δ; s=Δ-R;
    z=u-h=h(N-1)+m, 1<=m<=h;
    ℓ0=2k+1, ℓ1=2k+3, P=k+1,L=P+2;
    D0=(L-1)N+1,D1=D0+L-1;
    r=ℓ0z+ℓ1h=D0 s+D1R.

After k0=floor(s/R) base left evaluations put s*=s-k0 R>0,
    H0=h-m-k0 m>=0.
Write G=gcd(R,s*), R'=R/G, s'=s*/G. Assume
    G>=ℓ1, R'<=D0,
    z>=m(ℓ1+k0+R').

Then the actual original a=3 tangent rank at r is expected, min(3bc,r(b+c+1)). The earlier integer-spacing theorem is the case s'=1, R'=g; this proof uses no restriction on s' beyond 1<=s'<=R'.

## 2. Periodic support and simultaneous true Fourier modes

Use the previous exact W-kernel framework with arbitrary independent left channels preserving ALL baseline literal maps. k0 base channels consume full k0 m R W rows and divide a common segment polynomial F_base(X), leaving one m-vector a_j exactly at each longer short segment and zero at the others. Choose any fixed set J0⊆{0,...,R'-1}, |J0|=s', and let
    J=∪_{p=0}^{G-1}(J0+p R')⊆{0,...,R-1}.
This prescribes the cyclic short-segment lengths k0+1 at J and k0 elsewhere. Put G0=D1+k0D0. Long starts e_j obey successive increments G0 or G0+D0 according as j∉J or j∈J, and repeat
    e_{j+pR'}=e_j+p Eper,   Eper=R'G0+s'D0=r/G
for j in the first period. Each active first short start E_j=e_j+D1 (j∈J0) is a distinct integer in the first physical period [e_0,e_0+Eper), since it lies within its actual longer segment. Thus their exponents are distinct mod Eper.

Choose R' remaining extra poles, initially in the RIGHT specialization ξ_l^{D0}=q (common q nonzero of modulus 1), distinct ξ_l and u_l=ξ_l^{G0} by gcd(D0,G0)=1. All previous finite forbidden pole/root/inverse-power values are avoided by generic q on the unit circle. The weighted cyclic shift T(q) on long indices has weights q at J and 1 elsewhere. Use the exact positive left eigenrow convention f_τ(j)=τ^j/q^{number of preceding selected indices}, τ^R=q^{s*}. Since the pattern is R'-periodic, f_τ(j+pR')/f_τ(j)=(τ^{R'}/q^{s'})^p. Let
    ζ=τ^{R'}/q^{s'},  ζ^G=1.
For each such ζ there are R' eigenvalues τ, the R' distinct roots of τ^{R'}=ζ q^{s'}, all of modulus 1. The coefficients in this Fourier mode are the s' independent vectors
    A_{ζ,j}=Σ_{p=0}^{G-1} ζ^p a_{j+pR'},  j∈J0.
The G-mode transform over period copies is invertible DFT, with the sign convention exactly as displayed. The right reciprocal-numerator argument gives arbitrary H0-by-m polynomial P(τ) of degree<=R'-1; for ONE fixed mode ζ, its values at the R' different τ are independently arbitrary H0-by-m matrices by ordinary polynomial interpolation. Thus within this mode, W derivative rows have the exact form
    P(τ) (Σ_{j∈J0} f_τ(j) A_{ζ,j}),
one H0-row block per τ, with all left row forms freely independent for that mode. Any scalar factors from base segment evaluation are common/nonzero at each extra pole and can be absorbed into these coefficient maps. H0=0 is allowed (no W derivative rows).

Actual physical label t_i=ω^i sees within base W kernel
    Σ_{j∈J0,p} a_{j+pR'} t_i^{-E_j-p Eper}
       = Σ_{j∈J0} A_{ζ_i,j} t_i^{-E_j},
    ζ_i=t_i^{-Eper},  ζ_i^G=1.
The discarded common factor F_base(t_i^{-D0}) is nonzero. Therefore its actual literal equations act in EXACTLY the same mode ζ_i (not an unrelated decomposition). Each residue i modulo G gives one mode with exactly Eper=r/G labels.

## 3. True independent literal row forms modewise

Each physical source/target group lies on consecutive physical root indices, of size ℓ0 or ℓ1. Since G>=ℓ1 and G divides r, any group contributes at most one label to a given mode, including cyclic wrap. Thus for one mode the source literal row forms ℓ'_j are generically jointly independent parameters, one form per contributing source group, with only the common full-rank condition on whole source coordinate matrix (generic K_A dominance and arbitrary basis). Actual source nonzero scalar α and base evaluation factors can be dropped.

At each contributing target group there is only one label i in this mode. The actual pair-pure increments give ANY desired left form at that label, because all c_{H,j}(i)≠0 at common baseline poles and the source ℓ'_j span (C^m)^*. Different target groups have independent B_{H,j}. Ordinary target literal background and its nonzero scalar factors are harmless. Thus within this single mode ALL literal left forms are jointly arbitrary generic forms (subject to a nonempty source-full-rank open), simultaneously independently of the arbitrary W forms from §2. No assertion of independently arbitrary forms across different modes; we intersect finitely many nonempty rank opens in the SAME global coefficient parameters at the end.

## 4. Tight-frame matroid union proves exact FULL mode rank

Work in the common s'-dimensional right coefficient coordinates indexed by J0. Each W right row vector is v_τ=(f_τ(j))_{j∈J0}; all entries modulus 1. Since j∈[0,R'-1] distinct, characters on the R' roots of τ^{R'}=ζ q^{s'} are orthogonal for distinct exponents, and fixed column factors q^{-prefix} are unitary. Hence
    Σ_{τ in mode} v_τ^* v_τ = R' I_{s'},    ||v_τ||²=s'.
There are H0 copies of each v_τ with independent left forms.

Literal right vector at i=ρ+G n (0<=n<Eper) is w_i=(t_i^{-E_j})_{j∈J0}, again all entries modulus 1. Exponents E_j are distinct modulo Eper, and ω^G is primitive Eper-th root. Orthogonality of these characters gives
    Σ_{i in mode} w_i^* w_i = Eper I_{s'},   ||w_i||²=s'.
There is one copy per physical label. The two frames are on the SAME right coordinates A_{ζ,j}. In particular no unspecified generic quotient plane substituted for the physical right vectors.

Combine all repeated W and literal right rows into one vector family of size
    M0=H0 R'+Eper,
all equal norm squared s', with Σ v^* v = M0 I. For any subfamily S, let Q_S be orthogonal projection onto its span (dimension rank(S)). Then
    s'|S| = Σ_{v∈S} ||Q_S v^*||²
         <= Σ_{all v} ||Q_S v^*||² = M0 rank(S).
This exact density inequality (over C; no positive inner product used in the actual algebraic rank conclusion beyond this witness) works even for repeated or dependent right rows.

With each row tensored by an independently generic left form in (C^m)^*, the generic rank equals the m-fold union rank of this fixed right-vector matroid, by the determinant block assignment proof and Edmonds formula already used in the private-channel source. Explicitly it is
    min_{S} [M0-|S|+m rank(S)].
The density inequality gives lower bound
    min_{0<=x<=M0} [M0-x+m s' x/M0] = min(M0,m s').
The opposite dimension bound is immediate. Thus the entire stacked actual literal+W derivative row family on a mode has maximum rank min(H0 R'+Eper,m s'). No general position of the right vectors was assumed.

The nonzero rank minor for each mode proves a nonempty open in common P-coefficients, actual ℓ'/ordinary-η and baseline pure B parameters. Polynomial coefficient interpolation in §2 and target literal variations in §3 justify arbitrary left forms for one mode; the generic dominance chart remains valid by nonempty open intersection. Different modes need not use the same witness specialization. All mode opens intersect in the irreducible common parameter space. Their dimensions are identical, so sum of maximum ranks over G modes equals
    min(H0 R+r,m s*).
Adding k0 m R independent base W rows yields exactly
    min((h−m)R+r,m s)
on the original W kernel, just as in the integer-spacing theorem. All actual literal rows were counted, exactly r.

## 5. Return from the right specialization to actual geometry

As before, the equal-q pole specialization is only a nonzero stacked-minor witness in the product with arbitrary left maps; generic actual left freedom is NOT assumed on that closed specialization. The nonzero minor persists under nearby independently generic off-node poles and maps. The actual pure-channel freedom theorem applies to k0+R' poles by z>=m(ℓ1+k0+R'), so its nonempty rank-open intersects this stacked-minor open together with all earlier exact physical rank/denominator opens. Realize the chosen left maps by actual pure additions preserving every baseline literal row exactly. Scale these additions to dominate the fixed derivative background. The ordinary nested Schur argument on baseline literal-kernel and W-only coker proves maximal actual Q-dependent transfer in both column- and row-full orientations (as in the detailed integer theorem §6); then actual free-X perturbation and conic Gale equivalence give the stated expected tangent rank.

This theorem does NOT cover arbitrary relatively prime large R,s* (in particular G<ℓ1), primitive period R'>D0, or failure of the actual private-left redundancy budget. It can be consumed as an exact general periodic mixed-seam lemma, not a resolution of all min3 rectangles.
