# Remove gcd-one from the actual all-literal mixed a3 theorem: modewise active torus

30 December 2026 JST. This is a short exact mathematical addendum to `AOP-2-A3-CoprimeNonperiodicMixedRank-TorusActiveKernel-AllLiteralBins.md`. It removes ONLY its gcd(R,S)=1 hypothesis, with NO increase in pole count p. All other exact budgets, literal bin layout, true physical lifting, and signed-rank assertions remain unchanged. In particular it does not require R/gcd(R,S)<=D0, unlike the earlier periodic full-interpolation theorem. The following replaces §3 of the coprime proof; all other sections remain valid.

Let G=gcd(R,S), R'=R/G, S'=S/G. The same mechanical J={j_n=floor(nR/S)} satisfies
    j_{n+S'}=j_n+R',
so its pattern repeats G times. The physical long-start pattern repeats accordingly:
    e_{j+R'}=e_j+Eper,  Eper=R' G0+S'D0=r/G,
where G0=D1+k0D0. This identity follows by summing exactly R' gaps of G0 with S' additional D0 increments. For internal selected starts j_a=floor(aR'/S'), 0<=a<S', first-short exponents E_a=e_{j_a}+D1 are distinct inside one physical period [e_0,e_0+Eper). Consequently E_a distinct modulo Eper. For all period copies,
    E_{a+p S'}=E_a+p Eper.

## 1. Mode dimensions for the actual weighted-cycle active map

Keep the prior exact common-q right specialization and arbitrary polynomial P of degree<=p-1 where p=min(R,ceil(R/S)+1). No interpolation at R' points is needed. The weighted cyclic shift pattern is R'-periodic; its left eigenrow at a selected site is f_τ(j_n)=τ^{j_n}/q^n. Thus
    f_τ(j_{a+pS'})=f_τ(j_a) ζ^p,   ζ=τ^{R'}/q^{S'}, ζ^G=1
because τ^R=q^S. The G-mode DFT of actual segment coefficients
    A_{ζ,a}=Σ_{p=0}^{G-1} ζ^p a_{a+pS'}
is invertible, and the actual W map is block diagonal by ζ in these coordinates. Each block on m_A active left coordinates has m_A S' columns and H0 R' rows. The right weighted eigenvalue row factors and common reciprocal denominator do not mix modes; P(τ) may have any values permitted by its degree. We need NOT prescribe independently arbitrary P values within one mode.

By the global cyclic-convolution structural matching theorem in the prior proof, generic P on m_A active coordinates makes the ENTIRE W map onto H0 R rows and its restriction to the first m_A−1 coordinates injective. Since the map is a direct sum of G mode blocks of identical dimensions, each block is onto, and each earlier-coordinate restriction injective. Thus each mode active kernel has dimension
    d'=m_A S'−H0 R'=d_A/G.
Its projection to the last active scalar coordinate in C^{S'} is injective exactly as before. Call the resulting d'-plane K_ζ. This argument applies to the very same common P; no independent witness choices at modes required for W rank itself. If d_A=0 there is no active literal task.

## 2. Same torus scaling, distinctly weighted INSIDE each mode

Under q'=q λ^R and τ'=τ λ^S, the mode label ζ is unchanged, since S R'=R S'. As in the prior proof choose P'(X)=P(λ^{-S}X). The input coefficient multiplier at j_n is λ^{D_n}, D_n=S j_n−R n, and
    D_{a+pS'}=D_a,   D_a=−G (R' a mod S').
These weights are repeated across periods but DISTINCT within internal indices a=0,...,S'−1 because gcd(R',S')=1. Accordingly the projected active kernel in mode ζ changes to diag(λ^{-D_a}) K_ζ on its original scalar segment coordinates. The full active W rank/open and earlier-coordinate injection remain true by invertible scaling.

## 3. Exactly d_A consecutive physical target labels suffice for ALL modes

Take the same prescribed consecutive interval I of d_A target labels used in the literal bin layout. Since d_A=G d', this interval has EXACTLY d' physical labels in each residue class i modulo G (consecutive arithmetic sequence of step G inside the class). For label t_i=ω^i, the physical divided-base evaluation of a segment sequence is
    Σ_{a,p} a_{a+pS'} t_i^{-E_a-p Eper}
       = Σ_a A_{ζ_i,a} t_i^{-E_a},  ζ_i=t_i^{-Eper}.
Thus the actual literal active evaluation depends on the SAME mode ζ_i as the W block, not an unrelated Fourier splitting. Its d' rows for that mode are Vandermonde evaluations at consecutive powers of ω^G on the distinct internal exponents E_a mod Eper. Every d'-column minor nonzero after fixed nonzero first-row column scalars. Base factors remain nonzero common row scalars.

For every mode ζ fix a basis K_{0,ζ} of its last-coordinate projected K_ζ. The exact evaluation determinant on its d' selected physical labels is
    det(V_{I,ζ} diag(λ^{-D_a}) K_{0,ζ}).
By Cauchy–Binet and the unique maximum-weight basis of its column matroid under distinct weights −D_a, this is a NONZERO Laurent polynomial in the SAME λ, just as in the gcd-one proof. Different modes need not have the same greedy basis; the finitely many nonzero Laurent polynomials have nonzero product. Choose one finite generic λ avoiding all their zeros and the finite forbidden pole/denominator values. All d_A actual active evaluation rows are now independent on the active kernel, exactly d' per mode. No wasted rows and no arbitrary subset fullspark assumption.

## 4. Consequence

The original literal-bin proof uses only the existence of this full d_A consecutive target evaluation rank, and is unchanged. Its target-row freedom, source groups, all literal count, budgets and true nested Schur lifting are unchanged. Therefore the theorem
    `AOP-2-A3-CoprimeNonperiodicMixedRank-TorusActiveKernel-AllLiteralBins.md`
holds with **arbitrary gcd(R,S)**, retaining p=min(R,ceil(R/S)+1), the same private-left budget z>=m(ℓ1+k0+p), same full-target degree/redundancy gates and same finite target-label allocation gate. All genuine actual tangent-rank and signed conclusions hold within these gates. No primitive-period bound is required, no larger p is consumed, and no general arbitrary-ratio closure is inferred outside the remaining genuine budgets.
