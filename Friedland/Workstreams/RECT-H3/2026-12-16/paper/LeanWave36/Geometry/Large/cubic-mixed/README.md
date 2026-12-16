# Actual small-contact exclusion

The family transfer preserves the polynomial equations, the local
quotient cost and the simultaneous selected lifts on one common open.
Equivariance of the graph, rather than an independence assumption on
a moving plane, supplies the symmetry of the resulting equations.
The nonexistence of sections at a successful point test is used only
after carrying these lifts and equations to the paired marks.

For a strict tuple with 3L <= c, 0 < q <= floor(E/b), 3q <= a and
a^2 <= q^3, any actual single equivariant word as in word_movement31
has a < 512 M or q < 32 M. Thus a >= 1000 and 3L <= c <= 8L force
a < 512 M in a hypothetical failure, for all b >= a.
Applying the same directional bound with only min(floor(a/512),floor(q/32))
directions at each selected point also yields a² < 3072 H in this band.
No equality of the local rank M with the rank obtained by pooling all relations
is used. Exclusion of the remaining large local planes is still open.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
