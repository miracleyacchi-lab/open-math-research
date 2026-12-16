# Uniform avoidance of decompositions with two rank-one terms

A generic set of r>2(a+b) marked pairs annihilates no nonzero
bilinear form that is the difference of two decomposables.
The coefficients are chosen AFTER all marks. A form and each
marked pair on its zero locus are encoded in finitely many
polynomial charts of dimension 2(a+b)+r(a+b−1). In particular,
the exceptional fibres with zero first contraction are also covered.
Algebraic dependence gives a nonzero polynomial excluding all these
charts on a simultaneous open; no incidence heuristic, generic
specialization of unknown subspaces, or finite sampling is used.
This is a preparatory lemma, not a final tangent assertion.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
