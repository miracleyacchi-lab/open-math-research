# Next G9 odd replay (root dispatcher; do not spawn another lean worker)

Accepted files are listed only by matching `.accepted` manifests, not by a
`.strict.log` alone. Verify accepted hashes before reuse. The current stage
does not close GridSpan or any extra Scope. Even-wide prior proofs are not
rerun. See `ODD-SCOPE-1300.ja.md` for the exact limits of the arithmetic screen.

## Dependency path to consume
- Original G9 native roster `R=u+(t-q)+v*t`, `c=u+1+v`, `6≤t`,
  `1≤q≤t-2`, `(L-t+1)/2≤v`, `4*t≤L`, G9 equality
  `R+t*(L-t+1)=a*b`, critical budget, odd D, even u.
- `g9_odd_wide_normal_original_schedule1034` (consult acceptance)
  fixes the Step-A slot, exact paid stars, disjoint bins, reserve+seed
  stock containment, and left/right masses H,H for all u/2 normal bins.
  It does not itself assert the special slot's original hLocal,
  nor handle odd u's mixed terminal / t small / lone pair.
- `g9_odd_actual_pair_masks1300` (consult acceptance) supplies the
  exact split's target using the literal incoming bridge from the
  *next* cyclic bin, not independent target or scalar coefficients.
  Combine with the fixed Step-A special pay on the same stock only
  after disjointness and exact shape of those masks are shown.
- For each pair with `2≤u/2`: actual owner marks α,β, real
  penultimate i and terminal k in the incoming donor, retained book
  S with exactly four deleted marks; `tagP` maps slots 0,1,2
  to β,k,i; `tagQ` to α,k,i. The ordinary book needs
  `2 * (∑ owner, g8OneWayStarMass0203 (g8ActualFibreSelections0134 part sel owner)) = (t-1)*(L-t)-1`
  after deletion (not merely before deletion). No selected label in
  receiving bin can belong to the bridge donor because its entire
  trimmed stock is in a distinct source bin. The ordinary directed
  edge subtype is unchanged on actual labels after deleting i,k.
  To turn that into the exact retained mass, count both orientations
  in the chronological per-owner fibres and identify this count
  with twice the one-way star mass.
- `g9_normalized_singleton_rank1034` (older proof draft, not accepted)
  requires that exact mass, retained size R−4, the actual board/height,
  and both directions from each ordered selected original mark.
  Refactor its hPay into the grounded rank-DP, rank-one, and flat
  bound already in source. Do not assume either normalized block is
  full rank until provided. Their witnesses may differ; accepted
  `g9_normalized_pair_point0945` selects one point with both ranks,
  owner nonzero denominators, and the same bridge collapse.
- At that point `x i=x α` and `y i=y β`, one augmented transpose
  kernel gives two conormal slice functionals. The true owner arms
  give `∀ z, F (X j) z=0`, `∀ z, F z (Y j)=0` for each side.
  Old radial columns give the diagonals, actual singleton masks
  give ordinary stars, and the two shared bridge orientations use
  the opposite owner to kill the extra contribution. The two singleton
  augmented columns give the velocity tests. Consume P/Q quotient and
  normalized-kernel sources (verify status by receipt).
- Once both literal slices vanish, the required original local input
  is the output of accepted `g9_pair_hlocal_of_augmented_zero0857`:
  ```lean
  ∃ p : G9SameOriginalRaw0412 a b r → ℂ,
    Function.Surjective
      ((g9OriginalRawBlock0453 group extra l k rev D sel).map (eval p)).mulVec
  ```
  It first needs `Function.Surjective
  (g9PairAugment0857 D sel x y group extra l k rev i P Q v z).mulVec`
  at the **one** common collapse, then chooses nonzero δ in the same
  real geometry. Required auxiliary original owner arms are
  `∀ j, ∃ q, sel q = .inl (α, .inr (.inl j))` and
  `∀ j, ∃ q, sel q = .inl (β, .inl j)`; radial columns for
  i at P and Q are selected in the same bin.
- Special/nonexceptional hLocal, cover, disjoint masks and physical
  G9 GridSpan must all precede any official root update.
