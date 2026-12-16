# Repeated-node allocation without a generic-eigenvalue step

Let q=⌊m/ℓ⌋ and v=m mod ℓ. Use q−1 ordinary layers of ℓ coordinates,
a distinguished layer of ℓ coordinates, and one tail layer of v coordinates.
A slope is constant on each ordinary layer and on the tail layer. The
distinguished layer is never used in this allocation.

If q=1 the previously proved room inequality is 2δ≤v. Choose regular
twins at positions v−1−s and partners at positions s in the tail layer
for s=0,...,δ−1. The two lists are individually injective and disjoint.

For q=2 the room inequality gives 2δ≤ℓ. Use the first ordinary layer
with regular positions ℓ−1−s and partner positions s. For q≥3 only
δ<ℓ is needed. Split by parity into the first two ordinary layers:
regular s is in layer s mod 2 at coordinate ℓ−1−s; its partner is in
the same layer with index s replaced by its adjacent partner, s+1 if
s is even and s−1 otherwise. This adjacent index is <ℓ, adjacent
replacement is injective, and an overlap with a regular coordinate
would force opposite layers. In every ordinary-layer allocation, the
regular positions run through the final δ coordinates, proved by
explicit reflection, and their partners use the same designated slope.

This proves allocation of the repeated sample indices only. A separate
polynomial and linear algebra argument is required to establish the
test ranks and the simultaneous choice of actual opposite data.
