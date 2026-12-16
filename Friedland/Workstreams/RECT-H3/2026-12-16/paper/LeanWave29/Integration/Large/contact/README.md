# Pointwise contact choices through a common generic point

PivotSection28 compresses any polynomial equation matrix at a maximum-rank
specialization to a full-row-rank matrix A by a constant matrix of linear
combinations. Choose a constant right inverse B there. Then

    det(AB) v − B adj(AB) A v

is a polynomial kernel section for A recovering any prescribed kernel
vector v at the chosen point. KernelOrbit28 proves that the kernel of A
is the original kernel on a principal open: both ranks are maximal there.
No fixed complement, analytic extension or orthogonal Gram invertibility
is assumed. PolynomialPair28 applies this to the original pair tangent
equations at any label: each pointwise element of T_i ∩ S has a lift
through the chosen point, with polynomial first and second velocities.
The common annihilator equations must still be provided.

Replay with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
including Mathlib.Algebra.MvPolynomial.PDeriv, imports as in INPUT_SHA256
on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
