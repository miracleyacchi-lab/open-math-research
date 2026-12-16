# Upper34: first

Basis: open-math-research b620ca32733ff9acba491b58f05e70c311a63c97,
particularly NineSplitRoute25, KernelBool, PacketLowerAtlas, SplitFin26,
SplitGridBridge26, SplitLeaf26, PlateauEndpoint and imports. NarrowFirst27
applies the generic soundness result to all U0 keys; its example is the
literal GridSpan 13 13 43 109. The case count ignores any other route
that might also handle some keys.

The checked shards in this package give 962 distinct new critical-rank
endpoints in the narrow upper strip and hence 1,321
triples after projection within the very same rank. CENSUS.tsv counts
these memberships independently; those cardinalities are a Python diagnostic,
not the kernel statement. No claim of full narrow upper coverage, independence
of the entire dependency graph, or LTS acceptance.

Run `sha256sum -c SHA256SUMS`, then `python3 unpack.py` to restore any
compressed Lean sources (exact stream concatenation then gzip). Run
`sha256sum -c SOURCE_SHA256`. With Lean 4.33.1, Mathlib release
0df444a360eaa60ab8c11dca51a86af692955474 and earlier project dependencies
available on LEAN_PATH, compile the ORDER modules from here:

    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r m; do
      lean -j1 -M3500 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
    done < ORDER

The original compiled object hashes are included for provenance; paths can
change hashes across builds. The checked endpoint-to-grid bridge is
`RectangularH3.SplitBatch27.Batch.key` and projection within an equal-rank
interval is `Batch.project` (or `Batch.endpoint` via `plateauTop_spec`).
AOP roots use no auxiliary labels; each nonterminal proof is a genuine split
or relabel and each leaf uses one of the four constructors. The string
emitter is untrusted elaboration only: Lean's kernel checks the resulting
constructor proof directly. No native Boolean or external rank result is
needed. The shipped logs include compiler outcomes and axiom queries.
