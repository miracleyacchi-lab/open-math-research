# Upper34: sixth

The exact PaperInputs.smallUpper34 statement is now proved equivalent to
Three28 = SpanAt 19 19 188 ∧ SpanAt 21 21 231 ∧ SpanAt 21 21 235,
not to any stronger certificate language. See NarrowReduce28.smallUpper34_iff_three
in namespace RectangularH3.SplitBatch27.Narrow. Freshly reviewed base:
cd69133e1512a4adbafcfac56635ecac9f7b588c plus the fifth packet.
NarrowPay28A19 through A24 prove exact coverage up to the 48 preceding
keys; NarrowRoster28 and NarrowResult28 consolidate that with the earlier
lower six rows and give the unconditional actual GridSpan for a=13..18.
Narrow27Q0 and Narrow27B0 supply 45 more kernels; NarrowSlots28
consumes them. The arithmetic census of 25,714 covered formats and
12 remaining formats is independent of the exact kernel equivalence.
The three remaining plateau tops are tabulated in orem. Run scope.py
on the six packets in sequence to reproduce scope.log. Each .kernel.log
is a separate replay of the named earlier module only.

Search optimization (not a proof dependency): to cut a branch cheaply,
project the two unsplit axes to the complement of all radial and pure
labels. The remaining quotient of size d caps each owner's and each
auxiliary label’s projected support by d. The C++ guards are heuristics
only: all positive roots have their full literal derivations checked in
Lean, and no negative search result is used in a theorem.

The checked shards in this package give 45 distinct new critical-rank
endpoints in the narrow upper strip and hence 197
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
