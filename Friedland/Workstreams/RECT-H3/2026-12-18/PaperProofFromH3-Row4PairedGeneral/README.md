# Rectangular H3 item 4: common paired-format route

Scope: reusing the first paired witness, not re-formalizing a receiver at
a time with fixed pilot dimensions. The goal remains the original
bounded-grid statement at the critical rank. See WORKFLOW.md for the
implementation-first, independently-verified-second project workflow.

The common assembly allows different owner counts, row and column
index sets, and rank matrices. It preserves the actual physical
readback on one common marking tuple when passing from local ranks to
GridSpan. The third specialization uses the original cyclic heads and
the literal polynomial quotient. The middle bank layer builds checked
embeddings for arbitrary supported dimensions and allows reserved
successor marks; its local rank proof is the existing symbolic
Vandermonde proof, not a fresh finite matrix computation.

The ordinary comparison is (16,71,131;689). It contains 718 seats,
including 242 single-nested seats. The receiver-1/seat-36 receipt has
16 free donor coordinates and 8 reserved successor marks. This result
addresses the middle local rank for that shape, not actual membership
of every column or all receiver opens.

The neighboring two-ticket comparison is (17,71,128;722), receiver 1,
seat 36. The C-only replay evaluates both tickets on one identical
seed tuple and finds determinant 39480 modulo 65521. Generic Lean
lifting of a nonzero integer minor is distinct from formal verification
that this numerical matrix is the literal physical receipt. Neither
comparison is claimed as a complete integer-grid witness.

Proof contains strict plus independent kernel logs. Draft, if present,
is not a verified dependency. Replay arithmetic is not Lean proof
evidence. The first paired pilot (15,66,118;593) remains verified
at 5d394d4766b157fef9d9323c43d51434dda02142.

For the next ordinary input, the whole first receiver's third chart
uses 44 seats and 1,232 ordered columns. The exact same-mark
specialization is checked in `PairedOrdinaryThird0186`.
This is only the third factor of that receiver; it does not itself
show full joint rank or physical readiness.

The general middle chart guard, joint rank, and `paired_certificate_of_seats`
connector are verified. The connector keeps assumptions explicit:
actual origin of every column, exact projected middle readback,
one consistent third assignment, and simultaneous local middle rank.
It does not manufacture any of these hypotheses for a new format.

For the ordinary format, receiver 0/seat 0 uses exactly 28 physical
rows whose actual tangency on the shared chart is checked. This is a
leaf test of the generic geometry, not a full receiver proof.
`PairedOrdinaryUnitRank0186` additionally checks the exact middle
list for that same seat: distinct exterior labels, a local full-rank
polynomial matrix, and projection back to the actual 28 middle rows.
This does not cover other seats of the receiver.

[Ordinary and overlapping-donor receipt replay](../PaperProofFromH3-Row4PairedReceipts/README.md).
