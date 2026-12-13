# A selected binary minor at (14,14,14)

Start with the 69 binary points in Minor2744.lean. The last 14 are distinct coordinate triples (i,i,i). Each kills 40 entries of a possible vector in the kernel, by its three families of tangent equations. Their supports are disjoint, since a triple cannot have a majority of two different labels. The implementation checks the unit rows themselves. The number of remaining coordinates is 2744−560=2184.

Selected.lean permits an arbitrary list of actual tangent rows. The certificate supplies 56 groups of 39 rows, encoded as 12-bit indices. Each index is reduced modulo the total number of rows. A repeated or poorly chosen row would still have to pass the kernel test. After masking the known zeros, elimination over the two-element field uses the existing sweep_sound lemma. The selected_kernel theorem takes a vector killed by the full matrix, proves every selected row annihilates it, and deduces that it vanishes.

Minor2744.check is closed by kernel reduction. Fixed88.rank2744 uses the existing integer and complex lift from MaskedLift.lean and gives the grid witness at the exact prescribed rank. No numerical hypothesis is introduced.

The excluded index is 38 among the preceding 89 cases and 40 in the original 107-case table. Fixed88.iff_left identifies the remaining 88 grid witnesses with square H2. Fixed88.exact_of_all still requires the equality Fixed88.all = true. The 89-profile candidate comparison includes the 88 remaining profiles. Removing the two matrices of the resolved profile leaves 263 local and 88 common products over 131962 rows. Candidate evaluation is separate from kernel reduction.

Compile Selected and Minor2744 after Mask. Then compile Fixed88 and SelectedAudit after Decide89 and Minor2744. The earlier proof and its index ordering are kept unchanged.
