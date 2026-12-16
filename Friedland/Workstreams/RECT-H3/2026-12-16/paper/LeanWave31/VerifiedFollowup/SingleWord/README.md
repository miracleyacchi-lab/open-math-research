# One equivariant, nontrivial kernel word

At free maximal-rank marks with independent radial columns, every chosen
kernel vector extends to a polynomial section of the actual addition
Jacobian. OrbitKernel31 uses a Lagrange polynomial to kill all other
points of that orbit, then sums equivariant translates. This preserves
the chosen value exactly; an unweighted average need not. The resulting
polynomial relation holds everywhere, not just on a chart.

WordRanks31 uses that single word, not the sum of projections of every
kernel vector. On strict H3 failure it obtains a nonzero projected word
whose span S modulo radial columns has 0 < H < E, and the rank w of
every pair tangent modulo S is uniform on one common open. It proves
this via the actual local equation matrix and a relabelling of this
same word, not an assumed equivariant choice of a kernel basis.

The next movement estimate and numerical closure are distinct steps.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
