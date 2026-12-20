# HIGHER §1 fixed-pair auxiliary flag: explicit local section

Fix the actual pair configuration and its quotient W. Work on the original
Gale/solution stratum at a point where the dimensions in HIGHER §1 and
CONTACT_FLAG are locally constant. Use its original solution map T and
third factors z_i, not independently sampled contact planes. Here are
local charts using only minors of matrices already determined by that data:

1. Choose p independent columns of T at the point; the same columns on
   the nonzero pivot open form the local frame for P.
2. On the physical pair-velocity domain at i, use the matrix pairing
   a pair tangent velocity with those p columns. Its right kernel is
   exactly B_i=K_i^perp ∩ P^perp, expressed in actual pair coordinates.
   Fix a rank-size pivot A_i. In block notation the kernel frame is
   [-A_i^{-1} C_i; I] after permutation. The remaining equations
   follow because the original matrix has that exact rank, so its
   Schur complement vanishes.
3. Use the actual H_{T z_i} in this B_i frame: the matrix is
   N_i^tr H_{T z_i} N_i. The identical pivot procedure gives the frame
   of its radical, and N_i times that frame gives J_i in physical
   velocities. No arbitrary choice of J_i is needed.
4. Assemble the projected J_i columns in W*, retain the H independent
   original columns present at the base point, and use their transpose
   pairing with W. The kernel chart of this last rank-H matrix gives
   Z=(sum J_i)^perp. This retains exactly one fixed physical quotient.

All entries are rational with denominators nonzero at the starting
point. Thus the auxiliary flag is the graph of a regular local map on
this simultaneous rank/pivot open. For every tangent direction of the
original stratum, differentiate these rational charts along that
direction. The resulting derivative is an actual lift to the graph and
projects back to that very tangent direction (differentiate the
identity). Nonzero fixed-pair pivots are sufficient; no separate
generic-smoothness theorem is needed for these **canonical** auxiliaries.
This does not apply automatically to additional auxiliaries that are
noncanonical incidence choices rather than regular functions.

At fixed Z, the kernel of forgetting P lies in Hom(P,Z/P), dimension
p(pZ-p); the explicit chart above ensures the domain of this rank
subtraction is the same one as in the already-given support movement
theorem. Then `higher_moving_z_rank_charge` applies. Outstanding Lean
requirements: carry the original T/velocity/Hessian matrices over the
same coordinate neighborhood, their simultaneous exact-rank hypotheses,
and differentiate the graph. This note does not certify that Lean
construction or that original support movement.
