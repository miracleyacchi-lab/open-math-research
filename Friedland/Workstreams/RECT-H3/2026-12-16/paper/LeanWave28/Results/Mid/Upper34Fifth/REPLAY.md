# Upper34: fifth

Wave28 begins at the refreshed main cd69133e1512a4adbafcfac56635ecac9f7b588c.
Depends on the previous four packets, especially SplitBatch27, SplitGridBatch27,
NarrowCheck27, NarrowGeom27. The new five AOP shards have distinct top
keys and no overlap with previous keys or the top easy gate. The 502
additional roots can be consumed by Batch.key/Batch.endpoint; the generic
NarrowResidual27 module introduces a proved, compositional merge lemma that
will let a following module state the exact uncovered subgoal independently
of any search strategy.

Run scope.py with the paths of the five packets in order. It reads each
literal or compressed Lean table and checks the SHA and census. Its result
is recorded verbatim in scope.log; do not add the pointwise easy figure.
The extra three independent kernel logs are successful per-module replays
of the indicated preceding packet modules, not an assertion of independent
replay of this packet, the dependency graph, or the entire field.

The checked shards in this package give 502 distinct new critical-rank
endpoints in the narrow upper strip and hence 1,777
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
