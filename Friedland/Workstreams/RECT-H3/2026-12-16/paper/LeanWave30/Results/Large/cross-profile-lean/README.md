# The full pair-tangent profile across all cut sizes

CrossCells29 and CrossOpen29 specialize k owner pairs at diagonal
positions of a k-cross. They use k*b+(a-k)*k distinct tangent columns,
plus q=min(r-k,(a-k)*(b-k)) distinct outside radials in the complementary
rectangle. They prove independence on one principal open for each
specified cut. CrossRank29 passes to the full ambient sum and compares
it with the sum of quotient tangent ranks for any subspace S containing
all radial marks. CrossProfile29 gives the numerical necessary condition

    min(E, k*(L+1-k)) <= H + k*(L-m)       for every 0 <= k <= a,

where m is the local projected true motion rank, H its global span rank.
No sampling, conjectural independence or exact-threshold rounding is
used. The grid implication still requires the actual numerical
PlaneTest28 cover on all feasible pairs satisfying this profile.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
