# One differentiated word respects every full contact plane

Define the filtered velocity space `layer34` by constraining the
projection of each pair velocity to a specified target subspace.
Every motion must induce a *single* linear map D on all word values,
and D must respect every full local tangent intersection. A lower layer
bounds the next one by a basis of word labels modulo the already frozen
local planes; the current label can be omitted. This uses neither
independence nor a genericity assumption on the family of contact planes.

For the actual polynomial Jacobian, each local pair velocity satisfying
the equations of the word plane at a maximal-rank local equation matrix
is lifted through that point by a polynomial section. Differentiating
only the third marks leaves the pair tangents and all radials fixed.
The same D obtained by differentiating the equations of the word span
therefore respects every vector of the full local planes, not just the
single chosen vector per mark. The top layer has dimension > cH:
c copies of the word span are in the image and the nonzero word remains
in the kernel. These are structural bounds, not a complete H3 proof.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
