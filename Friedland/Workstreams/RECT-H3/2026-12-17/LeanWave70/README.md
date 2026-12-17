# RECT-H3: simultaneous triangular seed and spectral-open guard

The actual shifted triangular matrices have nonzero determinants, and the relative matrices obtained by subtracting the identity have separable characteristic polynomials because their diagonal entries are all distinct. The five actual images of the first coordinate block span the full coordinate space when 0 < s ≤ b ≤ 5s. The separate determinant and resultant lemmas verify polynomial guards for invertibility and simple roots after specialization.

Replay with the project's pinned Lean and Mathlib: build the existing PaperArcSolve65, then these modules. When the cache lacks Mathlib.RingTheory.Polynomial.DegreeLT and Mathlib.RingTheory.Polynomial.Resultant.Basic, compile those unmodified pinned sources in that order in an isolated import overlay, with the rest of Mathlib available. See the recorded checksums. Builds use ordinary Lean with warnings as errors for the project modules and standard axioms.

Converting a separable characteristic polynomial over the complex numbers to an actual Lean eigenbasis, preserving all paper constraints simultaneously in the interpolated family, and contact exclusion remain to be integrated. This is not an official H3 proof or checker result.
