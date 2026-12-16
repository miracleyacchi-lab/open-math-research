# Checked modules

## Third finite entrance: a=26, q=37, j=2

**Lean compilation.** The named `A26J2Q37Chain.checked` theorem is a
closed `Ticket` for a 98-by-98 integer matrix with a certified inverse
over the field of order 65537. Its direct axiom query is in the log.
This packet is additive to frozenEchoUnit41, not a replacement.

**Size and proof.** The old guard asked that any two of 98 free row
addresses that agree must have the same index. The new proof verifies
98 identities
`locator (B.idx i * 13 + B.pos i) = i`.
If two addresses agree, their keys agree, hence their table reads
agree and their indices coincide. This proves all 9604 implications
without enumerating those pairs. The lookup values outside the true
image have no effect. The table itself is untrusted.

The integer equation entries are tested with cap 600000, and the
inverse entry cap 131072 follows from 17-bit extraction. The product
bound 98·600000·131072 < 2^43 is checked before the packed-product
transfer. Evidence for column and extra-row responses is split into
at most five and six rows per proof respectively. The original
contact, coverage and inverse conditions remain unchanged.

**Open here.** This packet is one parity entrance, not a statement
for every width. The q=38 ticket and the separately verified axis
terminal are required before reporting `unit26`. First-axis insertion
and the complete H3 target are not asserted here. No independent
replay or official acceptance is claimed.
