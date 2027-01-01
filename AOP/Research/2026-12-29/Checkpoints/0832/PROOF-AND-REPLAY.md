# Arbitrary preassigned large-order appended sizes via multiple physical mover axes

PAPER addendum to NonlinearSystematicCode, which already removed all subgroup/divisibility restrictions. This further removes the repeated-largest size requirement and permits the remaining appended factors (including mover/spare axes) to be arbitrarily small. It is an exact sufficient gate for an EXISTING heterogeneous appended dimension list, with the explicit three-core to be chosen separately. No AOP/Lean universal claim.

## 1. Multiple actual mover axes and true slot bound

In NonlinearSystematicCode reserve any nonempty set V of extra physical axes for nonsingle movers, and reserve separate extra axes for the Csp used subset colors. The sets V and all color-spare axes are disjoint and beyond the first m basis axes. Put A=Σ_(l∈V)(q_l−1), the size of the actual list of nonzero offsets (l,η), η in the true alphabet l. For each basis i map its nonzero coefficient labels to this list with maximum fiber
    L_i=ceil((n_i−1)/A),
possible by enumerating both finite sets and distributing round-robin. A nonsingle flow with first nonzero basis coefficient x_i chooses its mover at w+η e_l with (l,η) from this map. Donor pattern unchanged. The same actual pairwise class Hamming distances hold: mover versus donor differs in |S| basis axes plus distinct mover/spare extra axes; donors follow the same color scheme. Every mover is private and adjacent to one high. In the actual higher-order donor correction the selected incoming mover arm is on its chosen physical l; l is outside the moved basis J and all donors' spare axes, so the literal expansion of that actual arm and immobile proper-term cancellation remain exactly the proved mechanism. There is no fusion of the V physical factors.

Given a physical mover word there is at most one adjacent high (min3), hence both its actual changed extra axis l and offset η are determined. For each first nonzero index i at most L_i coefficients map to this specific pair. Thus the new correct role bound is
    Bmove=Σ_(i=1)^m L_i ∏_(h=i+1)^m n_h.
The donor role bound and singleton arbitrary-fiber bound are those of NonlinearSystematicCode. Every signed baseline/repair/tree/count/probe step depends only on this valid role bound, privacy, class separation and the independent actual core gate, which are unchanged. Hence the exact scalar theorem of NonlinearSystematicCode holds with the multiple-mover Bcap.

## 2. A sufficient gate on an arbitrary sorted appended list

Let m≥4. Given ANY list of s actual integer dimensions q_j≥2, sort them so the first m sizes n_1≥n_2≥...≥n_m are largest. Assume
    min_i n_i≥4m, s≤2^m−1,
and that among the remaining axes one can choose Csp reserved color-spares and a nonempty disjoint mover set V having A=Σ_(l∈V)(q_l−1)≥4m−1. In particular taking Ksp=2^ceil(log2(m+1))≥Csp, the simple stronger count condition
    m+Ksp+4m−1 ≤ s ≤ 2^m−1
suffices for ANY sizes≥2 of all remaining axes: choose Ksp spare axes, 4m−1 separate mover axes, and ignore excess spares/colors. This count interval is nonempty for m≥6, since Ksp≤2(m+1) and the exponential upper bound dominates (check m=6; doubling 2^m outgrows the subsequent linear increases). The hypothesis only requires at least m large axes; no restrictions on small remaining factors. If fewer axes are available, the exact sum-of-offsets A gate may still suffice.

Because all remaining q_j≤n_m, we may choose arbitrary distinct supports I_j⊂[m] of size≥2 for all extras (there are exactly 2^m−1−m). The nonlinear simple indicator functions of NonlinearSystematicCode work, with no divisibility or equality assumptions. Thus ALL appended dimensions of the preassigned list remain physically unchanged. The code highs and symmetric assignments, including tree correction, are those of the proven nonlinear theorem.

For singleton direction j≠1 choose actual mover axis l(j)=1 (largest size), and inject all nonzero offsets. For direction j=1 choose l(1)=2 and the balanced offset map with maximum fiber ceil((n_1−1)/(n_2−1)). This works even for a UNIQUE enormous largest dimension. The exact singleton bound then satisfies
    Bsing ≤ s−1+ceil((n_1−1)/(n_2−1))
          ≤ s + n_1/(n_2−1).
Put n_min=n_m and τ=∏n_i. Since n_min≥16, m≥4 and s≤2^m−1,
    Bsing/τ ≤ 2^m/n_min^m + 1/[(n_2−1)n_2···n_m]
             ≤ 1/4096+1/61440.
For multiple movers,
    Bmove/τ=Σ_(i=1)^m L_i/(n_1···n_i)
            ≤(1/A+1/n_min)·Σ_(i=1)^m 1/(n_1···n_(i−1))
            ≤(1/A+1/n_min)/(1−1/n_min)
            ≤(1/15+1/16)/(1−1/16)=31/225.
The first bound uses ceil((n_i−1)/A)/n_i≤1/A+1/n_i. For donors the identical earlier binomial bound gives Bdonor/τ≤1/3, since n_min≥4m. Thus rigorously
    Bcap/τ ≤ 1/4096+1/61440+31/225+1/3 <1/2.
Every actual physical role has been counted; this estimate does not rely on random slot selection.

## 3. Consequences, including arbitrary small extra alphabets

The previously proved explicit skew three-core construction consumes only actual τ,H,P,M and Bcap≤τ/2, not the old repeated-largest or subgroup labels. Therefore for EVERY preassigned appended list in §2, adjoining its explicit skew core for any signed integer e (including zero) and the stated z≥M|e|+2 proves all ordinary ranks of the FULL physical product. For clarity the consumed exact rank arithmetic is as follows. In the skew core use a=τz+1, b=τ²z²+τz(H−1)−z−e, L=a+b−2, E=L+H, r0=ab−E, c=r0+z. Then D=ab+z=τEz−e and g=Ez=N0−r0D. The earlier explicit bound r0−Bcap g≥(2^m−1)|e|M² uses only Bcap≤τ/2, z≥M|e|+2; all genuine own counts through r0+2 are elementary-independent. The exact global critical is r*=P r0+M+M e/D, with D>M|e|; hence the actual lower and upper are R−1,R for e<0, R,R+1 for e>0, or R alone for zero. All ordinary ranks follow by the proved independent-lower/spanning-upper construction, not density alone.

Likewise the separate explicit low-aspect signed three-core construction (CP0284 strict balanced lower input at genuine own-count gate) applies unchanged for both signs. Put K=H−2. Positive slopes/intercepts are S=6Kτ, (α,β,γ)=(2Kτ+τ+3,2Kτ−τ−3,2Kτ), (A0,B0,C0)=(1,−1,−K), e=τK. Negative ones are S=8τK², (α,β,γ)=(τK²−1,τK²−1,6τK²+2), (A0,B0,C0)=(K,K,−3K), e=−3τK³. With x=S t≥max(3000,K,M|e|+2), define actual (a,b,c)=(αx+A0,βx+B0,γx+C0), Q3=αβγ, Q2=αβ C0+αγ B0+βγ A0 and r0=Q3 S t²+Q2 t. Then D=Sx, τN0−e=D(τr0+1), g=(D+e)/τ. The previous bounded-core proof verified explicitly r0+2≤floor(N0/D0) within the CP0284 exact strict lower scope (core aspect≤2 or≤9), g−1≥M|e| and r0≥Bcap g+(2^m−1)|e|M² using only Bcap≤τ/2. With D>M|e| we again obtain the same exact adjacent ordinary ranks R,R+1 or R−1,R with actual transfer and therefore ALL ranks. This is the low-aspect of the three-core only, not a ratio bound of the entire product. No appended dimension list is modified. In particular one may use a completely heterogeneous list with unique largest dimension, and all appended factors after the first m may be binary, ternary, or any prescribed small sizes, if there are enough for the exact mover/spare gate. For any prescribed minimum integer d≥2, the small axes can include d and otherwise arbitrary sizes≥d, and the m large axes can be chosen independently above max(d,4m); the full minimum is d when a small axis d occurs.

This is a conditional-on-an-explicit-list-gate existence theorem for the three-core sizes, not a claim arbitrary preassigned FULL formats have expected dimension. The exact arbitrary-core transfer gate permits other true own-independent cores with its arithmetic requirements. Major remaining cases include no supply of m moderately large physical axes, too few actual spare/mover axes for the constructed donor proof, and critical densities outside the exact gap/slot hypotheses.

## 4. Replay

Exact mixed role bounds for heterogeneous lists with unique largest dimension and every remaining axis binary, plus exact gap/slot signed and perfect arithmetic after adjoining the explicit elementary core and both signed low-aspect strict balanced cores. Tests do not enumerate codewords or tensors. The earlier core and nonlinear code proofs are consumed, not recalculated.

```python
#!/usr/bin/env python3
"""Multiple mover physical role gates, with all small appended axes binary."""
from fractions import Fraction
from math import prod
cases=0;lowcases=0
for m in range(6,11):
    Ksp=1<<m.bit_length()
    for scale in [1,100,1000000]:
        ns=[40*m*scale]+[4*m+(m-i) for i in range(1,m)] # unique maximum
        s=m+Ksp+4*m-1
        assert s<=2**m-1 and min(ns)>=4*m
        qs=ns+[2]*(s-m);A=4*m-1
        tau=prod(ns);P=prod(qs);M=P//tau;H=sum(q-1 for q in qs)
        L1=(ns[0]-2)//(ns[1]-1)+1
        Bsing=s-1+L1
        Bmove=sum(((n-2)//A+1)*prod(ns[i+1:]) for i,n in enumerate(ns))
        Bdonor=prod(n+1 for n in ns)-tau-1
        assert Fraction(Bsing,tau)<=Fraction(1,4096)+Fraction(1,61440)
        assert Fraction(Bmove,tau)<=Fraction(31,225)
        assert Fraction(Bdonor,tau)<=Fraction(1,3)
        Bcap=Bsing+Bmove+Bdonor
        assert 2*Bcap<=tau and tau*M==P
        for e in [-7,-1,0,1,7]:
            eps=abs(e);z=M*eps+2
            a=tau*z+1;b=tau*tau*z*z+tau*z*(H-1)-z-e
            L=a+b-2;E=L+H;r0=a*b-E;c=r0+z
            D0=L+c;D=D0+H;N0=a*b*c;g=N0-r0*D
            assert r0>0 and r0+2<=min(c,a*b-L)
            assert tau*g-D==e and g>=2 and g-1>=M*eps and D>M*eps
            assert r0>=Bcap*g+(2**m-1)*eps*M*M
            R=P*r0+M;star=Fraction(P*N0,D)
            assert star==R+Fraction(M*e,D)
            assert (R-1<star<R if e<0 else R<star<R+1 if e>0 else R==star)
            cases+=1
        K=H-2
        for sign in [1,-1]:
            if sign==1:
                S=6*K*tau;al,be,ga=2*K*tau+tau+3,2*K*tau-tau-3,2*K*tau
                A0,B0,C0=1,-1,-K
            else:
                S=8*tau*K*K;al,be,ga=tau*K*K-1,tau*K*K-1,6*tau*K*K+2
                A0,B0,C0=K,K,-3*K
            e=tau*A0*B0*C0;eps=abs(e)
            x=S*((max(3000,K,M*eps+2)+S-1)//S);t=x//S
            a,b,c=al*x+A0,be*x+B0,ga*x+C0
            N0=a*b*c;D0=a+b+c-2;D=D0+H
            r0=al*be*ga*S*t*t+(al*be*C0+al*ga*B0+be*ga*A0)*t
            g=N0-r0*D
            U,V,W=sorted([a,b,c])
            assert 161<=U<=V<W<(U-1)*(V-1) and W<=(2 if sign==1 else 9)*U
            assert r0>0 and (r0+2)*D0<=N0
            assert D==S*x and tau*g-D==e and g>=2 and g-1>=M*eps and D>M*eps
            assert r0>=Bcap*g+(2**m-1)*eps*M*M
            R=P*r0+M;star=Fraction(P*N0,D)
            assert star==R+Fraction(M*e,D) and (R<star<R+1 if sign==1 else R-1<star<R)
            lowcases+=1
print(f"PASS: {cases} unique-maximum/binary-small-axis signed/perfect profiles; exact multiple mover role gates, no tensor enumeration")
print(f"PASS: {lowcases} strict balanced low-aspect signed profiles; exact own core scope and both adjacent criticals")
```

```
a666021cffa9ac1c7808436b0a8db36f54113dbb2efeb4c8d2bae0488e0af4b3  -
PASS: 75 unique-maximum/binary-small-axis signed/perfect profiles; exact multiple mover role gates, no tensor enumeration
PASS: 30 strict balanced low-aspect signed profiles; exact own core scope and both adjacent criticals
```
