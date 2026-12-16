# A true integer-grid terminal for a deep high-aspect strip

For every strict triple satisfying 6a≤b, 3L≤c,
5L≤(⌊E/L⌋+1)² the theorem **strip_grid34** gives GridSpan a b c
at the prescribed critical rank, with no incidence, rank or
specialization hypothesis. Theorem **ratio_grid34** gives the explicit
subregion 6a≤b, 2000L≤a², 3L≤c≤8L. These are genuine restricted-domain
terminals, not an unconditional proof outside the stated strips.

Small local rank M is excluded by the p=q+2 owner-batch lower bound
and the full tangent flag with d=M. All survivors have b<M+⌊a/4⌋+2
and hence w=L−M≤L/5 in the stated aspect region. The full flag with
d=M−K at the least saturating K then contradicts the star charge
truncated at the same K, using the triangular bound when w<K.
The contradiction excludes an actual polynomial Jacobian relation;
only then is the verified complex-to-integer-grid theorem invoked.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
