# Upper34: third

Directly depends on the checked SplitBatch27.lean from the first packet.
Each module exports Narrow27<id>Proof : Batch Narrow27<id>Keys. Therefore
SplitGridBatch27.Batch.key applies with ha : a < 32 and hb : b < 128; both
follow from the narrow strip. Projection uses Batch.project or Batch.endpoint.
Untrusted search inputs are not required: all precomputed proof terms
are represented in the Lean source; the kernel checks every split/leaf.
The W, X, Y and Z streams are mutually disjoint and have empty intersection
with the first and second packets, checked by full (a,b,cTop) triple.
Counts are not estimates of the number remaining after other methods.

The checked shards in this package give 2,846 distinct new critical-rank
endpoints in the narrow upper strip and hence 6,970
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
