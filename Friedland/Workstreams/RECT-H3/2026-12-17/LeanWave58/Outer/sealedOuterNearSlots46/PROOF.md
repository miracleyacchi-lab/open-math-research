# Actual label bridge for LINEAR_NEAR

**Checked Lean, conditional.** Exact compiled source is in this packet.
The theorem fromRoster constructs a genuine bijection between the
dependent sums of original row and column labels, with every image at
an allowed receiving endpoint. It is not an unrestricted statement
about the existence of the compatible residual Hall matching.

An exact catalog on each side splits the original labels into
reserved edge × mark and disjoint residual components. The verified
\(3a(a+17)\le m\) bound pays all row reservations, and the receiver
capacity is explicitly a hypothesis. The provided residual Hall
bijection is consumed on exactly the indexed residues after
removing these reservations. Each reserved mark goes to the same
mark at the receiver of its actual edge. The proof records a total
bijection and shows that distinct marks on a given edge use distinct
original labels.

**O.** The paper's real cyclic owner and receiver catalogs, rounded
quotas, remaining Hall matching, and joint tangent realization
have not all been Lean-verified by this module. Nothing here claims
GridSpan, the full outer field, or completion of official H3.
