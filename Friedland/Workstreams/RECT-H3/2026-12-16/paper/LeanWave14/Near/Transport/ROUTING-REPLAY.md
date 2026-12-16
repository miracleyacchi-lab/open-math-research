# Wide first-gap pair routing

The even remainder after triple placement can be represented by whole
pair-packet copies. FirstGapPairRouting constructs a bijection of all source
and target copies avoiding a prescribed pair; this uses the one-forbidden
copy-label theorem and is an exact integral statement, not a search.
FirstGapPairFit provides the margin estimate needed to replace the sparse
corner argument in the wide regime, **provided** pair labels have been
identified with half the even capacity/demand, the total margins are equal,
and the chosen forbidden pair misses the already placed filled stars and
triples. In the narrow regime this stronger fit bound is not asserted.

Still required for this branch: formalize the filled-star placement and
capacity trimming, construct odd-parity triple assignment with ≤2 triples
per receiver, and choose an untouched pair in the required classes. Then
instantiate the packet geometry with ownership maps and ranks from ONE
common original configuration, and prove that the concrete mixedCore is top.
PacketMixedCore.grid_of_mixed_core already supplies the GridSpan bridge only
*after* this last hypothesis. Neither arithmetic nor integer copy assignment
establishes that hypothesis. The wide selector and finite-width fallback are
separate obligations.

Replay in matching mathlib: build FirstGapPairFit, FirstGapPairRouting, and then FirstGapChoosePair
separately, -j1. Imports: FirstGapTransportWide (Wave13) and
OneForbiddenTransport (Wave12), respectively.

The unresolved entry point is the first-gap slice
`∀ a b c, Strict a b c → 5 ≤ a → c = a+b-1 → GridSpan a b c (expected a b c)`;
the pair argument addresses only its wide negative-budget branch. The checked
`exact_iff_later` ledger reduction is conditional on its named earlier
certificates and requires a proof of the remaining `GridSpan` directly.
