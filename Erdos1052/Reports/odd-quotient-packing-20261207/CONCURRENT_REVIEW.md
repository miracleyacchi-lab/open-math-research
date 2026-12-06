# Concurrent work reviewed before publication

2026-12-07 JST. During this turn main advanced from
178147928dcc4eb0ab9999d9b9336a894a540a14 to
4fdf7cbce9e17dced81ecd9631ff25d68ec3a328, adding18 commits. The comparison
was inspected before writing. The fresh Erdős ledger blob is
341ff2a950f1c8809cb49d5875b37cefad77d8a0, and the entire starting ledger
is an exact prefix of it.

The new Erdős report was read in full:

Erdos1052/Reports/weighted-monomial-relations-20261207/PROOF.md,
blob7972433074d42820ea9965874503df5765acccd5, first report commit
7866913a47d8d1f8e58ab940358199e2039d2f63.

It treats the additional hypothetical setting of strictly nested binary
forests at fixed X and bounded leaf count, with finitely many eventually
pure growing rays. Within that setting it supplies weighted endpoint
height obstructions, excludes rational monomials of exponent spread3,
proves reciprocal linear independence, and studies dominant-height limits.
Its algebraic refinements depend on Ridout. Its own report explicitly
leaves H2, nonnested families, and general leaf growth open.

Those hypotheses are not supplied by the present quotient-packing theorem.
Repeated low leaves in different quotient forests do not establish nested
forests, bounded total leaves, a common actual host, or a forbidden endpoint
relation. Conversely, the monomial report does not make the complete new
quotient forests pairwise disjoint. Thus neither theorem closes the other's
missing premise, and the present statement of the remaining obstruction is
unchanged. This is a compatibility and scope review, not a rerun or complete
independent proof audit of the concurrent result.

The concurrent active import is retained as source data:
ResearchVerification.lean blob37f6dc8b5d49d923797b8606e192c62f08afde0c,
including WeightedMonomialArithmetic.lean
blobf26aeb9d6851a10a333d4f8ccd22591381b7fbe1.
This turn neither modifies that module nor claims its Lean/CI acceptance.

Concurrent Friedland work is also preserved, including ledger blob
eeb9d4783f3e7e74800a359589f37b97eabe3e42 and the bilinear-nonannihilation
and multiple-receiver-incidence reports. Those mathematical results are
outside this task and are not certified here.

Publication uses the fresh base tree and a non-forced compare-and-swap ref
update. The full report is read back at its immutable commit; the ledger is
then appended to a freshly fetched complete prefix and read back in full.
The final comparison must contain only this new report directory and the
Erdős ledger, preserving the concurrent contributions above.
