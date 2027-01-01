# Prescribed rational mismatch fraction on a fixed mixed appended list

PAPER addendum to PellConstantDensity. The prior ±1/10 limit is not essential. This gives an explicit INTERVAL of permitted rational relative mismatch targets, with exact true floor/ceil ranks and all earlier geometry/capacity gates. Earlier proof and audits kept unchanged.

Fix an appended list and either signed Pell intercept family of PellConstantDensity: same actual systematic code, independent low-aspect core construction from CP0284 lower only, Bcap≤τ/2, three fallback pools, negative additionally τ even. The fixed constants are τ,H=H_b+H_x,P,M=P/τ,K,S,α=β,γ. Write
    a_int=(τ−1−H_x)/τ
for the fraction of target-count capacity in the internal systematic box. The exact prior large-basis bound gives a_int≥7/8 and a_int≤1. At Pell iterate intercepts A,B,C define signed e=τABC, ε=|e|→∞, Lmax=max(|A|,|B|,|C|), with ε/Lmax→∞ and exact intercept identities from that proof.

Choose ANY prescribed positive rational ρ=p/q in lowest terms in the following open ranges:
* positive mismatch: 0<ρ<1/2;
* negative mismatch: 0<ρ<(a_int−1/2)/(a_int+1), in particular every 0<ρ<1/5 is safe uniformly on all such fixed appended lists.

Define exact positive margin
    δ=a_int−1/2−(1−a_int)ρ  for positive,
    δ=a_int−1/2−(a_int+1)ρ  for negative.
In the first case δ≥5/16 from a_int≥7/8 and ρ<1/2; in the second positivity is the stated exact scope. Choose ANY sufficiently advanced Pell intercept satisfying
    ε≥q(M+1)S²,
    ε/ρ ≥ max(4000,4τ,2H,90Lmax,4000(2^(m+2)−1)M,(2H_b+1)/δ).
These are explicit rational/integer tests, eventually successful by the proved growth ε→∞ and ε/Lmax→∞ (all other constants fixed). No new assumption on any physical dimensions.

Select the next STRICT multiple of S² above ε/ρ:
    D=S²(floor(q ε/(p S²))+1),  x=D/S=S t.
Then ε/ρ<D≤ε/ρ+S², and the exact offset satisfies
    0<Mρ−Mε/D=Mρ(D−ε/ρ)/D
               < Mρ² S²/ε ≤ M S²/ε <1/q.
Because Mρ has fractional part either zero or at least1/q, Mε/D is noninteger with
    floor(Mε/D)=ceil(Mρ)−1, ceil(Mε/D)=ceil(Mρ)
exactly. The sequence e/D tends to the SIGNED prescribed rational ±ρ from within its allowed range, because S fixed and ε→∞. This is not an assertion that e/D is identically ρ at each iterate; its strict one-sided approximation is precisely what ensures true nonintegrality even if Mρ integer.

Define a=αx+A,b=αx+B,c=γx+C and r0 by the exact polynomial from PellConstantDensity. Then all the same genuine identities hold:
    D0=a+b+c−2, D0+H=D, N0=abc,
    τ N0−e=D(τr0+1), g=N0−r0D=(D+e)/τ,
    r*=P N0/D=R+M e/D, R=P r0+M.
Since D≥90Lmax and D≥4000, the earlier slope bounds ensure actual core dimensions between D/10 and D, c uniquely largest, min≥161, strict balanced (other−1 product greater than c), aspect≤10. The exact CP0284 lower-only scope therefore applies. Since |e|/D<ρ<1/2 and D≥4τ we have g≥2, g/D≤2/τ≤1, r0≥D²/2000 and r0H≥2D. It follows (r0+2)D0≤N0, so all three actual own core counts are genuinely independent by that lower theorem. H≤D/2 and 0<|e|<D/2 meet the weakened path conditions from PellConstantDensity.

The internal target capacity is
    I=(τ−1−H_x)g−2H_b=a_int(D+e)−2H_b.
With Tflux=ceil(D/2)+ε≤D/2+ε+1/2,
    I−Tflux ≥ (a_int−1/2)D−(1−a_int)ε−2H_b−1 ≥ δD−2H_b−1   (positive),
    I−Tflux ≥ (a_int−1/2)D−(a_int+1)ε−2H_b−1 ≥ δD−2H_b−1   (negative),
which is nonnegative by the explicit growth gate. As Bcap≤τ/2 and τg≤3D/2, Bcap g≤D; thus r0−Bcap g≥D²/4000≥(2^(m+2)−1)MD≥(2^(m+2)−1)(M−1)Tflux, using D≥4000, D threshold and Tflux≤D. The same genuine role offsets, actual fallback physical donors, high-source privacy and local probe ranks already proved now all apply at the stated owner counts.

Therefore for each such rational ρ the infinite Pell-generated sequence has exact adjacent ordinary ranks
    R+ceil(Mρ)−1, R+ceil(Mρ)  in the positive case,
    R−ceil(Mρ), R−ceil(Mρ)+1  in the negative case,
and all ordinary ranks have expected secant dimensions. The appended factor list stays FIXED. This covers a dense collection of signed rational density limits in the explicit intervals; the low-aspect bound concerns the TRUE three-core only, the actual code/path/core/slot assumptions are mandatory, and unrestricted AOP/full preassigned format remains unresolved.

The replay below tests only the NEW rational-offset selection and all internal capacity inequalities on exact integer/rational profiles, not old Pell units, codewords, or tensor ranks. The theorem's simultaneous actual Pell intercept existence comes from the prior explicit proof.

```python
#!/usr/bin/env python3
"""Prescribed fraction D-selection and capacity arithmetic only."""
from fractions import Fraction
from math import ceil
cases=0
for m,n,s in [(6,24,57),(6,100,57),(7,28,58)]:
    tau=n**m;M=n**(s-m);H=s*(n-1);Hb=m*(n-1);Hx=H-Hb
    a=Fraction(tau-1-Hx,tau);assert Fraction(7,8)<=a<=1
    K=H-2
    for sign in [1,-1]:
        S=(28 if sign>0 else 8)*tau*K*K
        for rho in [Fraction(1,100),Fraction(1,10),Fraction(1,6),Fraction(19,100),
                    Fraction(21,100),Fraction(24,100),Fraction(1,3),Fraction(49,100)]:
            threshold=Fraction(1,2) if sign>0 else (a-Fraction(1,2))/(a+1)
            if rho>=threshold:continue
            delta=a-Fraction(1,2)-((1-a) if sign>0 else (a+1))*rho
            assert delta>0
            # Artificial offset only for this arithmetic replay (not a Pell intercept).
            eps=tau*max(rho.denominator*(M+1)*S*S,ceil(rho*Fraction(2*Hb+1,1)/delta),10)
            # Make the chosen D multiple of tau via S²; eps also multiple of tau.
            D=S*S*((rho.denominator*eps)//(rho.numerator*S*S)+1)
            off=Fraction(M*eps,D)
            assert 0<M*rho-off<Fraction(1,rho.denominator)
            j=ceil(M*rho);assert j-1<off<j and off.denominator>1
            assert D*delta>=2*Hb+1 and 2*eps<D
            g=(D+sign*eps)//tau;assert tau*g==D+sign*eps
            I=(tau-1-Hx)*g-2*Hb;T=(D+1)//2+eps
            assert I>=T
            cases+=1
print(f"PASS: {cases} prescribed rational relative density selections and exact new capacity gates (arithmetic only)")
```

```
d7c558862349d037979f05babfc603811a929df1a0535bcc633216d0719630bc  -
PASS: 42 prescribed rational relative density selections and exact new capacity gates (arithmetic only)
```
