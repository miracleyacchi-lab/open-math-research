# Differentiating the literal rank-one addition Jacobian

JacobianJet28 works for any polynomial matrix M, not assumed square.
At a maximum-rank point z every vector of ker M(z) extends to a
polynomial section u via section_at_max28. The equality M u = 0 holds
as a polynomial identity since it holds on a principal open. Thus
(∂M)(z)u(z) = -M(z)(∂u)(z) belongs to the image, with no analytic
selection or constant-kernel assumption.

ThirdSlice28 computes the derivative at a third mark of a single label
in the actual addition Jacobian. It is exactly the true pair component
times a third coordinate vector. Every such slice of every vector of
trueSpace28 is therefore in the Jacobian image, including the radial
generators by a separate direct calculation. If trueSpace28 is the
whole pair ambient, every target is the sum of its slices and the actual
Jacobian is surjective.

ProperContact28 gives true_interval28. Failure in any strict format
forces a single integer 0 < H < E such that generically
dim trueSpace28 = r+H, and on the same open each label supplies an
actual kernel component outside the entire radial span. Constancy is
deduced from polynomial generators and maximal rank. These are
necessary conditions, not an assertion of joint independence of the
chosen components or a proof of obstruction exclusion.

Replay with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
including Mathlib.Algebra.MvPolynomial.PDeriv and Monad, and imports as
in INPUT_SHA256 on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
