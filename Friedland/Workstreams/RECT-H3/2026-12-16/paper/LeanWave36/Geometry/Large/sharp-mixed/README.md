# One maximal relation in the cubic band

Every strict failure in the band a >= 1000 and 3L <= c <= 8L
forces a genuine maximal relation with the same ranks H and M
satisfying both the gauge-sharp constraints and a < 512 M and a² < 3072 H. An
arbitrary realisation of the numerical bounds does not suffice:
the word exists in the actual polynomial Jacobian kernel and the
same generic open carries the three ranks. No valid presumed failure
passes the numerical mixed test at any selection of owner count
and depth. The same word satisfies the two rank lower bounds simultaneously
for every admissible cubic quota, without a word varying with the
quota. The grid consequence retains a premise precisely for
the remaining large-contact range. This is not full H3.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
