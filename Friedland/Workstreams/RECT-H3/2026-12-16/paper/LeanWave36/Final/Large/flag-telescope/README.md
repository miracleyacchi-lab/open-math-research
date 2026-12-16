# Telescoping the restricted differential space

Let S be the word span, T_i the tangent spaces, U_I the quotient
sums modulo S, and Δ_k the dimension gained by adding a fresh label
to a k-element prefix. Suppose every label can be omitted in spanning
S and every proper prefix carries a subspace of dimension at least
k·d which every permitted derivative sends into U_I. Then a layer
gain along the prefix costs at most

    (dim S−k·d)(Δ_k−Δ_{k+1}).

Indeed omit the newly added label, span the quotient by a subset
of the remaining word labels, and use submodularity to evaluate the
exact intersection rank visible to each selected coordinate. Summing
the inequality gives a correction d·(D−Δ₀) to the former dim S·Δ₀
motion budget, where D is the full target dimension. This abstract
step records the exact hypotheses, not yet their realization.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
