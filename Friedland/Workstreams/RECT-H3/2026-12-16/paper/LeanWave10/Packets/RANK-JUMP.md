# One-slice rank jump

Given an old full tangent span with r labels and an integer k at most each
of the first two axes, the condition (a−k)(b−k)≤r permits adjoining a third
coordinate and k labels. At the new labels take the paired leading basis
vectors of the first two axes, and the new basis vector of the third axis.
The old factors are extended by zero on the new slice.

To get the necessary common old configuration, intersect the old full
Jacobian principal open with the open asserting radial projection spans the
bottom-right rectangle. The latter open has an actual witness by assigning
one basis-pair label per rectangle cell. The intersection uses two nonzero
polynomials on the same entire factor-coordinate space. For each tensor target
first solve the old slices by the old Jacobian. Choose the unused last
coefficients of the old third-factor velocities to independently solve the
bottom-right rectangle of the new slice. The new first- and middle-factor
velocities solve the leading rows and columns (do not count their
intersection twice). All contributions are literal addition-Jacobian rows.

Replay in order: PacketRankJumpOpen, PacketRankJump, PacketRankJumpGrid.
The final theorem is RectangularH3.Packet.RankJump.expected_jump. The rank
must actually jump by k and the rectangle inequality must hold. This does
not give unconditional coverage of the long nondivisible branch. In
particular no new long-axis region beyond formerly covered high-rank
boundary plateaus is claimed by this construction.
