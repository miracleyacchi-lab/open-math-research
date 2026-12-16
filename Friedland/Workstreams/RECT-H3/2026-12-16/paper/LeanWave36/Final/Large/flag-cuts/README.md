# Exact owner and saturation thresholds

Let q=⌊E/L⌋. On strict triples with 3L≤c and (q+1)²≥5L,
p=q+2 is an unsaturated owner batch and K₀=⌊a/4⌋+2 suffices for
saturation. The minimum saturating index K obeys q+1≤K≤K₀,
4K≤L and KL≤E+K²+L. The arithmetic uses true ceiling slack at
the lower and upper endpoints. A concrete subregion is obtained
from the elementary deficit bound in the cubic band.
This packet gives the thresholds; the geometric application is separate.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
