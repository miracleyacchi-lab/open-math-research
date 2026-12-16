# Strictly decreasing residual star costs

StarCharge31 proves a field-independent dimension bound for a family
of subspace sums. Assume the cost outside each fixed set I is uniform
and every proper partial sum admits two outside enlargements whose
intersection strictly contains it. The modular identity makes the
next cost at most w-1. Induction on the current cost then yields

    2 dim V <= 2 dim A(empty) + w(w+1).

Stars31 supplies the geometric intersection: a missing crossing
x_i tensor y_j cannot be diagonal, since the diagonal is radial. Nor
can either endpoint be touched. The missing product belongs to both
enlargements. Both incident star subspaces lie in the corresponding
actual pair tangent. Fullness of the crossed list and simultaneous
uniformity are separate hypotheses at this stage.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
