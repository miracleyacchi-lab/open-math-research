# Actual left stacked rank — RECT-H2 stage 15

Pinned source: 206ad431a75f4703acdeecdc1884b18822918bd3, §3.1. Base 7a8b838d0345cd71a5c76afa129de1ab50ec1754.

This module follows the original disjoint-support Vandermonde chart. Nonfinal actual columns are shifted by multiplication by the nodes. The final exponent reduces using the same group's monic nodal polynomial, whose constant coefficient is nonzero because all nodes are nonzero. A row dependence of the actual stacked matrix is tested on the first selected columns, their predecessors for positive row indices, and the final column of each group. These force all coefficients to vanish and give exact full row rank. This is a source candidate pending strict CI, not a generic rank or endpoint certificate. The kernel identification, common-open compatibility and other paper geometry must still be supplied. No change to the square workstream.
