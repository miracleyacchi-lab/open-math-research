# Prime-box exact arithmetic generator for bounded Euclidean room−1 packets (multiple donors)
New arithmetic theorem, 2027-01-01. Independent from specific capacity dispatch. Consumes earlier exact Euclid packet arithmetic and PrimeBox Bombieri distribution theorem. Gives arbitrarily many genuine integer formats with fixed Euclidean quotients/remainder structure, where one-donor star arithmetic does not apply. Actual geometric rank theorem must be separately proved for resulting slope/profile; no automatic nondefectivity or Lean claim. A concrete six-box seed family is included to guide new partial-matching geometry (not relying on previous skew ray or cert O1/O4 region, which do not apply).

## 1. Exact Euclidean parametrization and congruence
Fix w≥4, ell=w−1, integer t≥1, fixed positive integers kappa,n with gcd(kappa,n)=1 (otherwise m kappa=n c*+1 impossible). Let u=c* vary over integers satisfying n u+1≡0 mod kappa. Define
    S=w t+1,
    m=(n u+1)/kappa, p=t m+n,
    g=t u+kappa, q=(S−t) u+(w−1)kappa,
    G=S u+w kappa,
    d=S m+w n=w p+m,
    e=(S−t)m+(w−1)n=(w−1)p+m.
For sufficiently large positive u these are positive and e<d. They obey EXACTLY mg=pu+1 (compute m(tu+kappa)−(tm+n)u=m kappa−n u=1), q=ell g+u, G=g+q. Hence d q−G e = p u−m g=−1 by expansion. For large u, 0<u<g (t≥1,kappa>0), floor(q/g)=ell; also 0<kappa<u, floor(g/u)=t. The Euclidean packet of w vertices, t assigned paths per donor, n fixed spare paths, residual kappa per donor is therefore exactly as prescribed, not a limiting ratio. Donor count m→∞. 
Choose vector dimensions a,b,c with a+b+c=G+3, and core M=abc. Let D=d+G. The exact arithmetic condition for a room−1 critical rank r with r=dh+e is
    M ≡ e+q (mod D),   h=(M−e−q)/D.
Indeed set r=dh+e; then dM−rD=d q−G e=−1 and H=M−r=hG+q. Thus both rank and core-ordinary density integers, actual upper-critical r, never merely approximate. Conversely those exact room−1 identities force this M congruence. Choose fixed integer surplus Δ∈[0,w−1], and require c≡1+Δ mod w so c=1+w B+Δ, B integer; physically B E-blocks width w, distribute Δ positive surplus into at most kappa blocks (e.g. one block if Δ>0), widths sum c−1. This is an extra core-split profile, not implied by arithmetic.

## 2. Affine prime modulus from any one arithmetic seed, and exact fixed curve over each prime
Write A=S(n+kappa), B0=S+w kappa(n+kappa). Then
    D=A u/kappa+B0/kappa.
Choose one arithmetic seed u0 integer (possibly zero/negative) with n u0+1 divisible kappa, and integers a0,b0,c0 satisfying a0+b0+c0=G(u0)+3, c0≡1+Δ modw, M0= a0 b0 c0 ≡e(u0)+q(u0) mod D0=D(u0)≠0. This is only a congruence seed; no positivity or geometric proof at it. Let v0=|D0|, σ=sign D0. By Dirichlet choose primes π≡σ mod A, exclude finitely those dividing v0,w,S,n+kappa,kappa or small primes. Set j=(π−σ)/A, u=u0+kappa v0 j. Then D=D0+A v0 j=v0 π, u→∞ and u/π→kappa v0/A>0, m=m0+n v0 j so all p,d,G,e,q retain exact seed residues mod v0. Choose a≡a0 mod v0, c≡c0 mod w v0, b=G+3−a−c. This enforces core split and local full M congruence mod v0. 
Modulo π, D=S(m+u)+w(n+kappa)=0, so m+u≡−w(n+kappa)/S. Also A u+B0≡0 ⇒ G=S u+w kappa ≡−S/(n+kappa). Therefore sum core dims
    a+b+c ≡ 3−S/(n+kappa);
and required product e+q ≡ (S−t)(m+u)+(w−1)(n+kappa)
                  ≡ −(n+kappa)/S,
since S=w t+1. Thus EXACTLY the fixed plane cubic
    a c(3−S/(n+kappa)−a−c)=−(n+kappa)/S mod π
with nonzero rational product constant. No division by vanishing factors (π inverse exclusions explicit). Congruence mod π plus seed mod v0 gives full M≡e+q mod D by CRT, actual integer h,r.
For any positive target slope ratios x=a/u,y=b/u,z=c/u with x+y+z=S, take fixed small box in (a/u,c/u), b determined exact sum (off limiting relation O(1/u)). Steps v0,wv0 unit modπ, lengths positive constant×π (u/π fixed), choose box small enough ≤π, AP starts arbitrary. Prior PrimeBox theorem for fixed Ssum/T rational constants and such AP intervals gives Ω(π) integer points on the cubic for each sufficiently large eligible prime; elementary Fourier completion and Bombieri/Hasse-Weil bound independent of AP starts. Thus Ω(π) integer formats per prime with exact Euclidean integer counts, positive a,b,c,d,h,r and core B positive eventually. No claim every arithmetic ray satisfies a seed. 
Uniform leading h=Θ u²+O(u) for compact boxes with
    Θ=xyz/[S(1+n/kappa)],  h_b=η u+O(1) if balanced amongst B blocks,
    η=wxy/[S(1+n/kappa)],
since B=z/w u+O(1) and D/u=S(1+n/kappa)+O(1/u). g0=g−B=(t−z/w)u+O(1), c0*=u−Δ. This supplies exact public input to any actual Euclidean capacity theorem: check geometric profile for these slopes separately (e.g. cert O/C/T/S/N or alternative partial-matching gate), not inferred from arithmetic.

## 3. Six exact arithmetic box families with trivial signed seed, outside original O1/O4 dispatch
Take t=2,kappa=n=1,w∈{4,5,6,7,8,9}, Δ=0. Then S=2w+1,m=u+1,p=2m+1, d=S(u+1)+w,G=S u+w, D=2 S(u+1)−1. Seed u0=−1 gives m0=0,p0=1,d0=w,G0=w−S=−w−1,D0=−1; choose a0=0,b0=1−w,c0=1, sum G0+3=2−w, c0≡1 modw and congruence mod−1 automatic. No unphysical seed leaks into actual positive ranks. Choose primes π≡−1 mod2S, u=(π+1)/(2S)−1→∞; D=π. Exact cubic Ssum=3−S/2,T=−2/S. Choose c≡1 modw; CRT trivial v0=1. The box proof above generates Ω(π) positive integer examples for any fixed positive slopes summing S. Choose rational symmetric slopes
    x=y=4+7/(4w), z=2w−7−7/(2w)>0.
Then η=wxy/(2S), Θ=xyz/(2S), and `eta/x=(4w+7/4)/(4w+2)<1`, η>1. Also y>t+2=4; y−z/w=2+35/(4w)+7/(2w²)>3=t+1 when 4≤w≤9 (decreasing, at w9 >3); z<wt and z/(2S)<1/2. Thus strictly satisfy proposed additional FIXED-three-reserve, partial-coordinate-matching geometry inequalities
    z<wt, 1<η<min(x,y), y>t+2, y−z/w>t+1, z/[S(1+n/kappa)]<κ_tile, κ_tile=(floor(w/2)−1)/floor(w/2)≥1/2.
These are the uniform geometry conditions to be proved separately (same arithmetic usable for any other accepted geometry). They are materially outside cert O1/O4 region: h_b−(a−1) has negative leading η−x, so can't require matching all A rows; also P−c0*≈2u while h_b≈4u, so no private owner-free concentration. Need actual partial-coordinate matching and safe unused tile reservation route, not a reuse of those incompatible sufficient gates. The arithmetic above is complete and independent. Once that alternative physical geometry is proved/audited, yields all-rank nondefective boxes for these six fixed parameter choices t2,kappa1,n1, w4..9 with m=u+1 donors (unbounded) and one spare, unlike earlier single donor or original skew t6 ray. No actual rank assertion of these boxes yet in this arithmetic-only note.

## 4. Example exact small verifier of slope inequalities (not required for proof)
```python
from fractions import Fraction as F
for w in range(4,10):
 S=2*w+1; x=y=F(4)+F(7,4*w); z=S-x-y
 eta=w*x*y/(2*S); tile=F(w//2-1,w//2)
 assert z>0 and z<2*w
 assert 1<eta<min(x,y)
 assert y>4 and y-z/w>3
 assert z/(2*S)<tile
 print(w,x,z,eta,y-z/w)
```
All inequalities justified above by exact elementary formulas. Prime-box distribution reference and exact cubic irreducibility/additive sum proof as earlier (Bombieri 1966 Theorem 5). No re-run prior accepted geometry. No Lean.