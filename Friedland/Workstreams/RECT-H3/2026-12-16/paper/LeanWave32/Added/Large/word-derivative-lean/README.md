# Literal Jacobian derivatives in the compatible module

For an equivariant kernel section u(z) as obtained by OrbitKernel31,
WordDerivative31 differentiates only in the third-factor coordinate
z_{t,k}, and proves the exact Jacobian image of minus the derivative:
it is the k-th single-coordinate copy of the pair component at t.
The weighted projection operator combines the projected components of
this derivative to the corresponding single-coordinate projected
target. The pair tangent generators and radials do not change.

A single matrix of polynomial equations for the moving span of the
word gives one common derivative map for all labels, after descent
modulo the entire radial space. Thus the actual derivatives are in the
compatible module used by WordMotion31. The inequality and numerical
exit are not claimed by this module alone.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
