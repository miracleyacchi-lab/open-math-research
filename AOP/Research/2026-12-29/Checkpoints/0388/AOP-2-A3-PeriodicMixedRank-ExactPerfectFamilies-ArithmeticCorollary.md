# Nonvacuous exact perfect families for the periodic all-literal a3 theorem

30 December 2026 JST. Pure arithmetic corollary to `AOP-2-A3-PeriodicResidualSpacing-TightFrame-AllLiteralMixedRank.md`; no additional rank witness required. Gives infinitely many genuinely unequal, noninteger-overlap perfect triples within its exact gate, with primitive periodic ratio arbitrarily large across choices. This does not claim all formats on the affine lines (that needs the separately accepted seed-propagation theorem and its own conditions), nor that each resulting slope is novel relative to existing literature.

Fix
    k=1, 1<=s'<R', gcd(s',R')=1, k0>=0.
Choose k0 so that 3 does not divide
    D'=(k0+1)R'+s'.
This is always possible as k0 varies modulo 3: if 3 divides R', then 3 does not divide s'; otherwise one residue is forbidden. Choose N>=1 sufficiently large that
    R'<=3N+1,
    (N-1) D'/R'+1 > 5+k0+R'.
The strict second gate ensures the private-left budget eventually. Define
    E=(3N+1)D'+3R',
    C=(3N+2)D'+3R',
    B=(2N+1)D'+2R'.
Then C=E+D' and E+C=3B. In particular E<C. Since gcd(D',R')=1 and 3 does not divide D',
    gcd(C,E)=gcd(D',3R')=1.
There is a unique progression of integer t modulo E satisfying tC≡3 mod E. Take all sufficiently large positive t in this progression. Put
    G=(tC-3)/E,
    m=3N+1+tR',  h=tD'-3,
    z=(N-1)h+m,  u=Nh+m,  p0=u+h,
    R=GR', s*=Gs', s=k0R+s*, Δ=s+R=G D',
    q0=NΔ+R, v=q0+Δ.
All these integers are positive for sufficiently large t. We have z=u-h, z=h(N-1)+m, and h/m→D'/R'=k0+1+s'/R'>1, so 1<=m<=h eventually. Also
    H0=h-(k0+1)m = t s' -3 -(k0+1)(3N+1)>0
eventually, and
    z/m → (N-1)D'/R'+1 > 5+k0+R',
hence z>=m(ℓ1+k0+R') with ℓ1=5. G increases without bound along the progression and eventually G>=5. Since gcd(R',s')=1, gcd(R,s*)=G, exactly the primitive periodic ratio used in the theorem. All its inequalities hold for large t.

The true ambient physical label count from the source/target side is
    r=3u+2h=(3N+2)h+3m
      = t[(3N+2)D'+3R'] -3 = tC-3=GE.
From the other side,
    2q0+v=3q0+Δ=(3N+1)Δ+3R=GE=r.
Thus define actual vector dimensions
    b=p0+u=2u+h=(2N+1)h+2m=tB-1,
    c=q0+v=2q0+Δ=GB.
We have r-b=p0, 2b-r=u, r-c=q0, 2c-r=v exactly; in particular b,c<=r<=2b,2c. Also 0<h<u, p0=u+h strictly between u and 2u; q0<v<2q0 since 0<Δ<q0. The q0 division is literally q0=NΔ+R with 0<R<Δ. The s division s=k0R+s* has 0<s*<R. This is the genuine both-noninteger unequal Fourier gate (not the old integer degree or equal short-long chain family).

Finally
    mΔ-hR
      = (3N+1+tR')G D'-(tD'-3)G R'
      = GE =r.
For a3, the exact expected tangent difference is
    3bc-r(b+c+1)=uv-p0 q0-r=mΔ-hR-r,
as follows from b=(r+u)/2,c=(r+v)/2,p0=(r-u)/2,q0=(r-v)/2 and Δ=v-kq0,h=p0-ku. Therefore these triples are genuinely PERFECT, r=3bc/(b+c+1), not a nearby noncritical rank. By the periodic theorem, their actual tangent rank is 3bc=r(b+c+1).

The dimension pairs lie on the affine ray
    b = (E/C)(c+1),   equivalently c+1=(C/E)b,
since tC=GE+3 and 3B-C=E. E/C<1, so c>b for large t. As t increments by E, G increments by C, giving an infinite compatible progression of true perfect pairs. Since gcd(C,B)=1 (the coefficient determinant 2(3N+2)-3(2N+1)=1 and gcd(D',R')=1), this G progression is the exact congruence class for c=GB to be compatible with the integral affine ray. The parameters R',s' can have arbitrary coprime ratio with R' arbitrarily large by choosing N larger, unlike the single integer-spacing case s'=1. No claim all these slopes differ from previously established special affine rays. If full adjacent-rank affine propagation is desired, its independent seed bridge must be consumed with its exact room/sign and progression conditions; this corollary itself supplies the true perfect seeds only.
