# Uniform full tangent intersections of the actual contact span

Write R for the radial span, S for the span of R and all pair components
of actual Jacobian kernel relations and T_i for the pair tangent at i.
Separate the true projected motion J_i from B_i=(T_i∩S+R)/R.
ContactPlane30 proves J_i ≤ B_i and bounds the rank of T_i modulo S by
a+b-2-d whenever dim B_i ≥ d. LocalSections30 constructs local-plane
witnesses from constant-rank polynomial sections, without assuming the
existence of Jacobian relations inducing all B_i. UniformLocal30 proves
a single generic M=dim B_i at every label using relabelling, polynomial
charts and intersection of finitely many opens. If m=dim J_i and H=dim S/R,
then m ≤ M ≤ H and M ≤ a+b-2.

This is a structural lemma. No numerical rank exit is assumed or claimed.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
