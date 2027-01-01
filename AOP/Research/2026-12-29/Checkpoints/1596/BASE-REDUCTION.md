# Exact short upper PERFECT-boundary base reduction to a genuinely smaller marked problem (with actual CP1015 two-aux enlargement)

Companion to variable-a stable short two-axis induction source SHA256 `21c589d8395a7d540d57c20c050abe2438b7253862e85c8427debb449d24caaa`. Reduces exact upper-equality bases, not nonperfect first stable bases or arbitrary AOP. Uses accepted actual two-aux-only theorem CP1015 source SHA256 `12f819c4b2112f6ba8259a58b372baf5f5a04cf8b575ef44666780c7ec2e6230`, independent audit SHA `859ff7e4f8b9fbabe9e18fe9d2fbde5899aaad37822a5b3f9d26de4afa76240f`, and exact inverse splitting CP1033. Must prove actual remaining marked seed; no assumed generic marked ranks. Independent review needed.

## 1. Arithmetic of an exact upper-equality boundary

Literal a>=22,b>=a,c=b+a−2−τ, integer 1<=τ<=a−2. F=a+b+c−2, theta=a(2b−τ)/4, f=theta−floor theta. Let U=floor theta+1 and suppose ACTUAL exact perfect equality abc/F=U. By exact x formula this means

```
s = 4(1−f) ∈{1,2,3,4},
F = a τ(2a−4−τ)/s.
```

Writing K=2a−4−τ, b=(F−K)/2, c=(F−τ)/2. Then true ordinary ratio per largest-axis subslot

```
ell = ab/F = a/2 − aK/(2F) = (a τ−s)/(2τ).
```

Reduce ell=r/q with coprime positive r,q. Parity s≡a(2b−τ)≡aτ mod2, hence numerator aτ−s even and **q divides τ**, 1<=q<=τ<=a−2 STRICTLY smaller than a. For a>=22, τ>=1,s<=4 ⇒ ell>=a/2−2>=9>1, and a−ell>a/2>1. Perfect n=U=c*r/q integer ⇒ q|c. Also F=a+b+c−2 and (ell=ab/F) gives (q ab=rF); mod q, F≡0 since gcd(r,q)=1, q|c, hence **b+a−2≡0 mod q**.

## 2. Actual last-axis inverse split and exact marked profile

Split largest axis c into c/q actual coordinate q-subspaces. In each put r genuine ordinary points, outside ordinary marks produce n−r actual q-direction auxiliary fibers, exactly as CP1033 inverse ordinary splitting (each child has same generic actual labelled parameters; common rank opens). Thus sufficient to prove actual full marked rank of (a,b,q; r ordinary, **u=n−r** aux along q only). This is raw-perfect:

```
 r(a+b+q−2)+q*u = q a b,
 u(b) = (a−ell)b − ell(q+a−2).
```

The expression nonnegative at literal b (n=c ell≥r). More generally u(x) integral exactly when x+a−2≡0 modq since q u=(a q−r)x−r(q+a−2), gcd(r,q)=1. Define b' the LEAST positive integer in this congruence with

```
 b' >= chi = ell(q+a−2)/(a−ell) >0.
```

Then b'<=b since actual b satisfies. Furthermore chi<q+a−2 (ell<a/2), so b'<chi+q≤a+2q−2<=3a−6. If chi integral and b'=chi fine, u(b')=0 possible. This is actual smaller marked base of min no greater than q<a, other width b'<3a, exact ordinary r unchanged and raw-perfect. No need to construct original b≈a². 

## 3. Exact enlargement of marked B width by q (consumes true no-ordinary two-aux theorem)

Suppose actual marked base (a,x,q; r ordinary, u(x) pure q-aux) full. Enlarge B from x to x+q, retaining r ordinary and add aq−r new q-aux (since u(x+q)−u(x)=q(a−ell)=aq−r). Specialize B as actual old x and new q coordinate subspaces; put all ordinary and u(x) q-aux labels in old B support, and remaining aq−r q-aux labels in new B. Then old child exactly existing marked base (same ordinary/aux local factors). New B slab dims a,q,q receives ZERO ordinary, aq−r genuine aux along original q-axis from assigned q-aux, plus r genuine new-B-direction aux from complete B-arm of each old ordinary (their other actual factor marks). Raw budget q(aq−r)+q r=a q² = ambient. CP1015 exact full arbitrary threefactor TWO-aux theorem (no ordinary, two directions widths q,q and untreated width a) applies: heavy thresholds use residual dimension q a−r=q(a−ell)>q and q a−(aq−r)=r=q ell>q, so central expected rank formula gives full ambient exactly (q>=2). If q=1, both directions width1, marked problem elementary matrix/pure or existing CP1075 denominator1, no CP1015 width1 assumption needed. 

The old and new actual child ranks are obtained on SAME actual parent mark variable product as CP1033: old own ordinary variables and old q-aux unrestricted, new B-aux from those old actual ordinary A/q marks, new q-aux own variables unrestricted. For each child projection onto its literal variables dominant; actual full proofs give nonempty rank-opens on common irreducible parent product, intersect. Actual supported tangent+aux spans direct over B subspaces. Therefore enlarged marked whole full, still raw-perfect. Iterate (b−b')/q integer. Then original ordinary perfect full by §2 equal last-axis split; delete/append all ordinary ranks. 

Thus EACH exact upper-equality boundary for a>=22 reduces to actual raw-perfect marked seed (a,b',q; r; only q-aux u(b')), with q<a and b'<3a. Seed still genuinely required, often registry methods may handle, no inference solely from smaller width. In combination with stable +2/+2 induction can consume such certified boundary base to extend upper same parity short ray, but this does not automatically cover other parity/τ or nonperfect bases. No finite width sweep, no Lean.
