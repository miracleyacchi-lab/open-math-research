# Sequential raw-block elimination clarification for the private-batch full transverse candidate

This note makes the specific multi-scale orders of AOP-Certificate-CentralStrictAspect-PrivateBatchSubstitution-FullTransverse-Candidate.md §6 unambiguous. It is a clarification of that proposed proof, not a new global theorem. Physical graph and all slot-selection gates remain as stated there.

All rank computations here concern the true leading compatibility/transverse equation matrix on LL conormal coefficients after the exact curve-only pivot reduction. Fix a sufficiently large scale parameter L, use finite actual mark velocities at those values, and only afterward take small physical deformation parameter ε. Curve compatibility T0 is independent of all extra ineffective velocities. The row operations below are ordinary invertible row additions/scalings on the leading equation matrix; a nonzero leading combined minor then gives the actual finite-ε rank as already described.

## Stable RAW LH reserve rows

For any reserved low row u outside U0, its LH owner cols are ordinary high cols WITHOUT any HH owner. Thus NONE of the ordinary HH or exceptional extra B motions is present in its LH transverse equations. The raw C p=d detector rows for this u have support only in that same row's LL variables. Their V0 coefficient block is

    L^10 B_u + O(1),

where B_u invertible (the chosen local detector witness); all their off-V0 coefficients are O(1) (primary effective velocities only). Therefore its inverse has operator norm O(L^−10), and eliminating any term of size O(L^t) supported on c_(u,V0) by THESE RAW rows leaves offstrip terms of order at most O(L^(t−10)). No global strip inverse or hidden coupling to other low rows is used.

## Clean RAW HL rows at V0

A low col v in V0 is not ALT. Its q HL owners are ordinary high rows (private high rows have their unique HL edge in ALT). Its raw transverse block has support only in that single low col's LL coordinates, with U0 coefficient block L^10 A_v+O(1), A_v invertible. The only possible growing off-U0 coefficients are scale L^6 from extra motions of ordinary MIXED high rows incident to v: HH-only high rows have no HL owner (so neither ordinary HH packing scale8 nor exceptional HH-only scale6/7 contributes here). These mixed motions are all supported on their assigned fresh reserve low rows. Each such off-U0 coefficient may therefore be removed using the raw stable LH detector rows of that reserve row, which are invertible on its V0 coordinates as just proved. The multiplier for this removal has size O(L^−4), and the induced coefficients outside that reserve row's V0 are O(L^−4). Primary off-U0 coefficients are bounded already. Thus the resulting CLEAN HL block still has U0 coefficient L^10 A_v+O(1) and bounded off-U0 coefficients. Its elimination inverse has norm O(L^−10).

Consequently any old strip×strip term of size L^20 on U0×V0 can be eliminated by the clean HL rows for each col in V0, incurring residual terms at most L^10. This is the sequential raw-row justification of the earlier two-step estimate; we do not invert a globally perturbed full strip matrix and then assume its unused inverse entries are small.

For the selected fresh low cols of ORDINARY MIXED HH owners, the strengthened graph condition places no HL neighbor from any ordinary mixed row at those cols. They are normal (outside ALT) and their raw HL equations have U0 pivot L^10 A+O(1), other coefficients bounded. Thus a cross strip term of order L^16 on U0 times such a selected col eliminates to O(L^6). This is the other specific cleaned-row use. At special private-high-row selected cols, their own U0 cross terms of order L^16 are already lower than the desired scale19 so no such elimination assumption is needed.

## Private dominant block inverse and leading selectors

For a given private high-col HH owner in its exceptional HH-only row, the C selected coordinates are in one dominant alt col v* at C distinct fresh reserve rows. The true local detector matrix on these C coordinates is a fixed invertible C×C matrix times a diagonal of powers L^19 or L^20, according to the assigned X scale6 or7. Primary contributions are lower order; the other alt col motions in this private high col have scale10 so their coefficients from those X supports are at most L^17. Left multiplication by the inverse of the chosen local detector block (norm O(L^−19), since its fixed matrix is invertible and minimum diagonal power19) gives coordinate selectors and all other-alt contributions vanish as L→∞. This avoids claiming a common single normalization exponent when the selected rows have intentionally unequal scales. The same owner's exceptional high row has no HL strip, so no other large X terms arise. Its ordinary HH neighbors use the single dominant X support as already proved, and their ordinary V0 cross terms are removed by stable reserve LH raw rows.

The first-order private LH/HL detector blocks likewise have fixed invertible coefficient blocks times diagonals of powers L^10/L^13; use each local inverse (norm O(L^−10)) separately. All other contributions to those first-order rows are lower than10. Thus their leading coordinate selectors are exactly the assigned private strip cells, even though the chosen dominant slot scales are unequal. These local inverses are not a global Schur assumption.

## Remaining proof scope

After the explicit raw cleanup, the HH detector estimates and slot supports in the candidate §6a-e give the intended combined leading coordinate-selector matrix. This clarification only establishes the stated local scale bookkeeping. The actual graph/slot selection, nonempty generic rank opens and all final joint-rank deductions of that candidate remain subject to independent mathematical review. No claim beyond its literal strict aspect gates; the prior independently accepted bounded residual theorem stands separate.