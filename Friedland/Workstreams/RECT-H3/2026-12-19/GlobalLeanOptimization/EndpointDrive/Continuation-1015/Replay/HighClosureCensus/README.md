# Latest high composition: exact scope logic and active artifacts

Latest published source after odd D2/A17Third is
`OfficialAfterA17ThirdAndCase3aTwoOdd1000.lean`, Git blob
`cc11839d32e8e73411399723953a49f39fd10db3`.
Ordinary full-high + DirectFour is already accepted `OfficialHighAfterDirectFour0959`.
Frozen full-high supplier is `Case3aValidMinimum0925`.
All direct object pins are in ACTIVE_INPUT_SHA256SUMS.

`latest.py` compares the exact active headers (prefer source paired with
byte-identical .olean) and size of the candidate union. Run from the
restored workspace. `file-deltas.py [--summary]` adds paths and hashes.
These are file totals, not RSS, proof checking or a complete binary
extension trace. No Lean was run by this census.

- Current latest + frozen Valid: 5,745 nodes, 3,942.693 MiB raw.
- Compared to high + DirectFour: add 215/96.411 MiB, drop only the 11,144 B direct-high wrapper.
- Compared to high + AllFour: add 178/85.156 MiB; likewise drop that wrapper.
- Odd D2 alone adds 40/16.641 MiB beyond A17Third. No missing names/assets.
- A5 active bridge leaves' grandchildren are listed in a5-children.log.

## Typed reordering
For Scope P, U, V, `afterHit (afterHit P U) V` is pointwise
`P ∧ Cap P ∧ ¬U ∧ ¬V`: Cap of an already filtered point follows
from its carried old Cap and subset inclusion at c+1.
Thus `afterHit (afterHit P U) V = afterHit (afterHit P V) U`.
If U implies V pointwise, the same argument gives
`afterHit (afterHit P U) V = afterHit P V`.
For integer-high I = high ∧ slack and full high H, I implies H.
An ordering can therefore absorb only that redundant I predicate
without weakening the exact final residual. It does not discharge any
remaining geometry or remove unique witness dependencies. The four
in-scope old integer/A17/odd proof wrappers account for at most
1,271,288 B, not the 96.411 MiB latest union increase.

Exact preferred result (not verified by this audit):
```lean
H3Exact ↔ Ends (afterHit scopeAfterCase3aTwoOddA17Third1000
  sharedSpineCase3aHighHit0848)
```
One route applies the frozen Valid to the current exact latest root.
A second route moves the same high cut earlier using the proven DirectFour
high root, appends the same certified hits, then swaps/absorbs at the scope
level. Both routes require actual downstream witness supply and the stock
environment to close the final unconditioned theorem. No accepted cut
may be removed except a proven subset redundant after the full high hit.
