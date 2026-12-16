# Eliminate auxiliary coefficients before comparing projection ranks

LinkedProjection28 generalizes the original stack-rank argument to a
polynomial matrix on any finite index type J and any retained set of N
coordinates. On one principal open each ρ-coordinate rank is constant,
even with unretained moving coefficients. CommonProjection28 then shows
that permutation transport of the retained subspaces on generic points
suffices for equality across all projections. The transport need not hold
at the exceptional specializations, nor for a particular basis.

LiftEquations28 applies this to the genuine polynomial augmented matrix
[R|−X|−Q]. The kernel projected onto its first block is exactly the
canonical outside relation space modulo selected radials and lifts.
This is an identity for every specialization, with no preselected basis
of a varying quotient. Physical choices of marked sections and permutation
transport are separate inputs, not claimed here.

Replay with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
including Mathlib.Algebra.MvPolynomial.PDeriv, and dependencies listed in
INPUT_SHA256 on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
