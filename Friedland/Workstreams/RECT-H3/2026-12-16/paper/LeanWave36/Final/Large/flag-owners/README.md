# Lower bound for the span of selected local intersections

The p² opposite first/second velocities in the owner batch are
independent genuine gauges, bounding its dimension by p(a+b)-p².
The d simultaneous independent directions per owner under p+d<=b
remain independent modulo the selected radials. In the quotient by all
radials, every subspace P containing all p selected local intersections
then satisfies

    pd + min(E, p(L+1-p)) ≤ dim P + p(L+1-p).

In particular the selected intersections supply pd dimensions whenever
p(L+1-p) <= E. This is stronger than bounding the global span alone.
The claim is a generic subspace bound, not an ambient rank conclusion.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
