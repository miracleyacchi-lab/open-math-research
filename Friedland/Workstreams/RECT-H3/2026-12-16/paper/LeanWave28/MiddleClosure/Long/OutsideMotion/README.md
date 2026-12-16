# Actual tangent lifts furnish the outside motion

The Wave25 outside-motion hypothesis is now derived by formal partial
differentiation of the polynomial equations for a section over the common
marked factors. All outsider equations hold on the same family; a
principal-open identity suffices by section_generic28. For a selected
tangent lift at a label outside the differentiated set, both marked
factors are constant when differentiating an outsider variable. Only the
lift coefficients vary, so its derivative remains in the actual pair
tangent. The derivative of an outsider radial is either zero or the
literal marked first factor inserted in the differentiated row. This
proves moving_jets28, not the existence of the required section.

Anchor cd69133e1512a4adbafcfac56635ecac9f7b588c. Replay with Lean 4.33.1,
mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (including
Mathlib.Algebra.MvPolynomial.PDeriv) and compiled imports as in INPUT_SHA256
on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
