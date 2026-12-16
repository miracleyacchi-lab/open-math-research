# Upper34: second

Directly depends on the checked SplitBatch27.lean from the first packet.
Each module exports Narrow27<id>Proof : Batch Narrow27<id>Keys. Therefore
SplitGridBatch27.Batch.key applies with ha : a < 32 and hb : b < 128; these
follow from the narrow strip. Projection uses Batch.project or Batch.endpoint.
Untrusted search inputs are not required: all precomputed derivations are in
the Lean source and every split/leaf is checked by the Lean kernel.
The U1..U3 and V0..V12 streams overlap at 495 identical endpoints (a,b,cTop);
CENSUS.tsv is set union by the full triple, removing the first packet's keys.
The diagnostic does not count two proofs of one endpoint twice.
The first packet's U0 set is disjoint. Counts are not estimates of the
number remaining after other methods.

The checked shards in this package give 9,665 distinct new critical-rank
endpoints in the narrow upper strip and hence 12,429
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
