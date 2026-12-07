# Concurrent research checked before publication

The continuation began from main `ef1202e41014ddcb7c68fb0fc5ce16bd9af2ecf3`. Before publication, main had advanced to `720f94a86f9082a2c43bec3420ffc5c6fd227754`, and the Friedland ledger had one additional append-only research entry, `exact-pair-rectangular-20261207`. Its complete proof was read and its scope compared with this continuation.

Pinned source: [Exact pair-group partial conormal for arbitrary rectangles](https://github.com/miracleyacchi-lab/open-math-research/blob/720f94a86f9082a2c43bec3420ffc5c6fd227754/Friedland/Research/2026-12-07/exact-pair-rectangular/PROOF.md), Git blob `544e0497e9b211267da0cc9e2e4015ab167dacd8`. The exact body is copied as `sources/CONCURRENT_EXACT_PAIR_RECTANGULAR.md`.

That work gives the generic partial conormal for a two-dimensional first-factor group in arbitrary rectangles, including overmarking. It retains the correlation of the omitted mixed long arms. For near-square rectangles with an even first dimension it reduces the remaining map to fewer than half as many mixed points as the first dimension, and proves the expected rank when the balanced remainder vanishes.

It explicitly leaves the singleton/three-dimensional-group problem and arbitrary odd pre-tail anchors unresolved. It therefore does not close the remaining gap stated in this continuation, and is not used as an unstated input in the Borel proof. Its own finite tests were not rerun or counted as new checks here. Its new Lean declarations concern arithmetic identities; no geometric verification is inferred from them.

All of the concurrent entry and unrelated repository changes are preserved by merging this artifact tree and a ledger append onto the latest observed main tree, with an expected-head, nonforced update. No older ledger prefix is replaced.
