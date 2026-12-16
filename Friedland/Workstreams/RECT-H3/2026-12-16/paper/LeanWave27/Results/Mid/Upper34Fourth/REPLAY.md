# Upper34: fourth

This packet closes the entire narrow upper PaperInputs strip for every
a=13..18 via NarrowGeom27.upper_grid specialized with the six compiled
theorems NarrowPass27A{13..18}.all{13..18}. Their namespace is
RectangularH3.SplitBatch27.Narrow. The generic theorem proves the
analytic gate without geometric hypotheses, and projects each verified
endpoint only to its own constant-rank interval. For a=19..24 the same
implication is proved but not the whole table needed by it. The DAG
shards used for a=13..18 originate in packets one through four; all
of their exact endpoint lists are checked by reduction in the six
NarrowPass27A modules. The two new separate DAG shards in this package
refer to a=18 only. Their count below is incremental, not the total
covered by the complete a=13..18 strip.

Use scope.py with the paths to packets one through four in that order;
the output matches scope.log. Pointwise easy includes non-top cases.
Only the disjoint analytic_tops line should be added to route_set.
Dependencies: first three packets as well as MidSpareCritical and
MatchingCovers from the prior fixed main revision. The proof of the
deficit bound is shared in derivation with the upper-35 endpoint work.

The checked shards in this package give 20 distinct new critical-rank
endpoints in the narrow upper strip and hence 65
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
