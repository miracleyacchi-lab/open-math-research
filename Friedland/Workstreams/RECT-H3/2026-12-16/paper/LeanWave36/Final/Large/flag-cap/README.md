# Strict arithmetic for the high-contact flag

Write L=t, E=H+D, L=M+w. If 3L≤c, 5w≤L, 2≤w≤D, 5≤K≤min(M,L/4),
5L≤K² and KL≤E+K²+L, the critical slack, triangular and K-clipped
star bounds are jointly incompatible with the charged inequality

    cH + (M−K)(D−w) < rM + Hw.

This module is pure arithmetic and does not itself provide any
geometric premises. A later adapter is required to yield a grid point.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
