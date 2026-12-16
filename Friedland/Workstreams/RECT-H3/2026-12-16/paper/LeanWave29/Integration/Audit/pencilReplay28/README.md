# Upper35: eight prior Pencil dependencies

This is supplemental evidence, not a proof module. All eight listed
compiled modules passed the original Lean 4.33.1 LeanChecker
`replayFromImports` check with their own existing imports. No proof
relies on this driver. Pairs are bounded for memory; each module has
its own call. See VERIFIED.tsv and the corresponding logs.

The compiled import graph of Upper35 contains 271 project modules:
163 in its own sequence, 100 also reached by the Narrow/Upper34 graph,
and precisely these eight prior Pencil modules. Every shared project
object hash and list of project dependencies is identical. The graph
comparison by itself does not replay proofs. Neither this packet nor
the separate branch checks constitute acceptance by the official
checker or completion of the remaining H3 branches.
