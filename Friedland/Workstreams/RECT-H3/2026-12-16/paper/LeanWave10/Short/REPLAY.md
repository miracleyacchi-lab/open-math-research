# Exact critical short-axis width lift and seed route

Lean 4.33.1 pinned Mathlib, one thread, 3072 MiB cap, warnings as errors.
Build order HardCriticalG59, CriticalLiftG59, SmallSeedArithmetic.
Imports are the already checked wave9 SingleLiftG59 and ManyPair, wave5
GlobalEasyG59, wave4 ShortDirectSeeds, and wave2 OddFinal.

The lift short_width_two consumes a genuine previous critical witness
and proves an actual enlarged tangent witness at old critical rank+a
for every strict short format. Both hard graph sizes are covered. If
critical rank does not jump, this is the critical enlarged witness.
short_upper_of_seeds is unconditional on the diagonal; below the
diagonal the only argument still needed is the true witness at each
direct, critical first-width seed. The direct enumeration is proved
by kernel reduction for first axes 5 and 6 and leaves three seeds
outside the checked b<=8 band, whose matrix certificates are separate.
The finite enumeration is not claimed to replace any unbounded seed
coverage theorem.

The remaining fixed-axis 5 seed, 5×10×12, rank 24, is kernel checked in
seed-five/ShortSeed5_10_12.lean. Use the Base, Chunk0–Chunk6, then assembly
order. Its dependencies include ReducedSound, ReducedRows, ReducedPartsRows
from Wave9 finite; all row checks are definitional, using the supplied
GF(2) data. The certificate uses no native decision axiom.

ShortFive.lean (requires BinaryThroughEight) proves short_five_all:
all strict c≤L for a=5, unbounded in b.

ShortFourFive.lean proves short_four for all strict c≤L with a=4,
without finite tangent matrices beyond the previously checked b≤8.
