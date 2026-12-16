# Explicit owner counts for long third axes

For any strict format and the actual single-word window, take
p=min(a,ceil(b/2)), d=min(M,b-p), rho=pd-H. QuotaRoute32 proves
p<=a, p+d<=b, d<=M, rho>0 and H+rho=pd whenever
* c>=3L, or
* 4a<=3b and c>=2L, or
* 2a<=b and c+1>=L+b.

It proves the more general sufficient counting condition
r<=p(c+1-L), E<=p(b-p). Indeed the strict movement bound gives
H(c-L+M)<rM<=p(c-L+M)M and E bounds H strictly. All ceilings and
integer parities are handled. This eliminates the size assumptions
from the owner selection on these ranges, not the distinct mixed
incidence test. No unconditional spanning claim is made.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
