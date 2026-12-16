# Strict movement bound from the true addition Jacobian

For every strict triple, failure of SpanAt yields one equivariant
polynomial relation u(z) on the actual three-factor addition Jacobian,
and fixed H,M with 0 < H < E, 0 < M <= min(H,L) and

    c H < H (L-M) + r M.

All dimensions are on a simultaneous open. Here r is the critical
rank, H is the dimension of the span S of the projected pair components
of u modulo all radial products, and M is the common dimension of the
intersection of S with each full projected pair tangent. It is neither
the rank of a Hessian nor the projection rank of the entire kernel.

WordDerivative31 differentiates the genuine polynomial Jacobian
relation only in third-factor coordinates. The raw radial vectors and
pair tangent generators are fixed in these directions. Differentiating
one common matrix of polynomial equations of S produces, for each
direction, a single linear motion for all labels. Radial annihilation
and the descent through the quotient are proved, not assumed.

WordMovement31 obtains the generic tangent dimension from the one-owner
cross bound and the radial intersection. It combines the previous
module with the abstract compatible-tuple estimate in WordMotion31:
the compatible image contains all c copies of S, and the original
nonzero projected word belongs to the kernel. Thus the inequality is
strict. This necessary condition on strict failure is unconditional.
Eliminating all numerical candidates and proving H3 are not claimed.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
