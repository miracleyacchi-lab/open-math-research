# Omission of a third-axis basis for actual kernel motions

Fix literal pair and third marks z, the addition-Jacobian kernel K,
the full radial span R, and the subspace J_i of pair components at
label i of elements of K, reduced modulo R. These are not arbitrarily
chosen contact subspaces. Every linear functional on the third axis
contracts a genuine tangent relation to a radial sum. Dual functionals
to any independent p-list of third marks (in particular p=c) then
recover every omitted pair component modulo R from the outside labels
of the **same** relation (ThirdOmission29).

Consequently the sum of all J_i is unchanged by omitting this list,
and H = dim(sum J_i) is at most the sum of the ranks of the remaining
J_i (ErasedSpan29). No genericity is needed for the erasure identity
itself beyond that independence. For any prescribed list the
independence holds on a principal open. MotionRank29 identifies
dim J_i >= d with true independent lifts and extends these from a
maximal-rank point with independent radials to a common principal open.

These are necessary conditions/bridges, not a full H3 proof. Sources
use Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules of INPUT_SHA256 built on LEAN_PATH.
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
