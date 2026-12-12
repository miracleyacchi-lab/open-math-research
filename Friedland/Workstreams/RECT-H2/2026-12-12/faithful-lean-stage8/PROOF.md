# Actual weighted evaluation moments — RECT-H2 stage 8

Original source: 206ad431a75f4703acdeecdc1884b18822918bd3, castling-exact-repair-and-unequal-floors/PROOF.md §3.1. Base 84de3d5acb2b43a26b7d2466ba67b2b572cdf233.

WeightedMoments.lean implements the exact Laurent exponents with the common shift by one and variable-length group labels. The original left exponent range -1,...,3s is extra=1; the right range -1,...,3t-1 is extra=0. The selected inverse rows annihilate the 0 and 1 moments and the inverse and square moments become the two consecutive insertion matrices. Right factors are read in transposed orientation in the original proof. Zero-length paths are included. These are actual weighted evaluation identities conditional on a left inverse of the same evaluation matrix. Existence of the invertible charts and their full stacked ranks, path assembly, structured repair and diagonal Hall selection remain separate obligations. No generic independent entries are introduced.

Source candidate, strict GitHub Actions pending; not the unconditional H2 and not an official submission. Square modules and desktop runner untouched.
