# Generic equality of intrinsic projection ranks

For polynomial equations on the N outside coefficients, stacking identity
rows on any ρ coordinates records exactly the corresponding projected
kernel rank plus the original matrix rank. The simultaneous principal
open on which all stacked ranks are maximal needs no predetermined minor.
A relabelling witness taking one relation kernel into another after each
permutation then forces equality of all projected ranks. No polynomial
equation matrix or relabelling is silently postulated for H3 itself.

Anchor cd69133e1512a4adbafcfac56635ecac9f7b588c; imports include
RelationSpark28 and Gale.RankOpen. Replay with Lean 4.33.1, mathlib
0df444a360eaa60ab8c11dca51a86af692955474 and compiled imports in
INPUT_SHA256 on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
