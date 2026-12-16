# Scaled marked cores: any consecutive scales

Lean namespace RectangularH3.Wide29. The new interface Scaled.rise lifts an exact marked core at (a₀,q,p,t,W) to (a₀+qk,q,p,t,V), for some V≤b, for t≥1, 2≤q≤a₀, q≤p, q+p≤qa₀, W≤b, a₀+qk≤b. It no longer requires W≥q or p+q≤qW. When the requested lift actually needs extra width, one paid pure slab fits.

For Strict a b c let R = expected a b c. Ladder.joined proves GridSpan a b c R under the explicit conditions

- l≥2, r,x≥1, k≥0, q=r+x, p=x(lr+1);
- (l−1)x≤(l+1)r+1;
- a=l(l+1)r+2+qk, b≥l(l+1)x;
- q divides c and qR=pc.

Ladder.coprime_joined may use coprimality of q and p instead of q dividing c. The proof constructs real owner counts under two scales l,l+1 and automatically derives c/q≥l(l+1) from critical volume and ordering. No extra Frobenius, parity or divisibility hypothesis on the number of copies is imposed. This is a sufficient subdomain, not an unconditional PaperInputs field. Inputs beyond these numerical gates still need other theorems.

Dependencies: prior WideScaledRibbon36, WideDilatedTiling36 and their transitive dependencies. Build WideScaledRise36 and WideLadder36, then WideLadderBudget36, then WideLadderFinal36 in the same module path. Compiler logs are per module. Independent replay logs use leanchecker on the resulting modules, not the official checker.
