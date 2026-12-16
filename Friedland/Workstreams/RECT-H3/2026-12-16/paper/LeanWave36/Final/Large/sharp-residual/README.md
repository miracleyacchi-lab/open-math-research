# Exact projection of the sharp maximal-word inequalities

This is a diagnostic theorem on inequalities, not a claim of existence of
a defective configuration. Write L=a+b−2, r=expected, E=ab−r. For every
strict triple with L≤c and 16≤L, sharp_projection34 proves

    (∃ H M, SharpWindow33 a b c H M) ↔ L < E.

The reverse implication uses the explicit **abstract** pair
H=M=min(r−c,⌊2L/5⌋). Thus the seven sharp numerical conditions alone do
not close the residual range, independently of finite search, and one
must add further geometry. grid_low34 is the direct true-Jacobian grid
consequence when E≤L, without a size gate. It overlaps prior coverage
and is not counted as an additional domain. These results do not assert
the existence of an actual maximal kernel word from an abstract pair.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
