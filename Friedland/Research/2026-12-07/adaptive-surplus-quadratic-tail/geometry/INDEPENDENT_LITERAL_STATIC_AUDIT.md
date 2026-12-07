# Independent static audit of the adaptive literal checker

2026-12-07 JST. Reviewed `../root/verify_adaptive_literal.py` and its recorded `ADAPTIVE_LITERAL_CHECKS.json`. This was a source-and-output audit; no additional parameter scan was run or used as evidence for the arbitrary-dimension theorem.

## Result

No substantive discrepancy was found between the checker and `ARBITRARY_SURPLUS_SCALED_COPY_PROOF.md`.

The checker constructs the original radial equations separately at all `a` first-factor nodes. It includes every other node in each radial system, checks the exact radial rank `a-1`, and retains exactly `nu` actual free variables per first slice. It then reconstructs the four mixed equations per marked tensor, including the general core-tail correction expressions. Its elimination computes the residual map from these equations; it imports no saved Schur matrix, Schur kernel, or detector producer.

The last rank check first verifies injectivity of the homogeneous reduced matrix of size `4k` by `nu*a`. Only after this check does it extract the `gamma` by `gamma` residual detector. Thus it does not insert arbitrary abstract residual rows or assume their independence.

## Construction checks

The fixed small nu3 matrices are the five-slice/four-mark gadget used in the proof, with nodes 1 through 5. The nu1 gadget has nodes 1, 2, 3, a star-only mark, and first covector `(1,-1,0)`. All active copies use scale `6**group`. The first covector matrix is fixed by the weights `scale**(gamma*j)` and annihilates all marked first factors. The assertions also check that the marked long factors annihilate the first `gamma` reserved-coordinate covectors.

The adaptive assignment computes Ferrers row lengths, cumulative offsets, and distinct weights `gamma*i+offset[b]+c`. It completes the selected powers to full permutations of the correct reserved lists. It explicitly checks the divided-difference degree bound. Both unpadded and padded configurations appear in the recorded controls. Node differences and square differences are checked nonzero modulo the selected prime, as required by the radial and padding reductions.

The matrix products use signed 64-bit integers followed by modular reduction. With prime 1,000,003 and the dimensions of the 18 recorded cases, both elementwise products and matrix-product sums stay below the signed 64-bit limit. Python's arbitrary-precision integers handle unreduced node powers before conversion. This audit does not assert that the same implementation is safe for arbitrary unchecked larger matrix dimensions.

## Recorded outputs

The JSON reports `status=PASS`, `finite_controls_only=true`, and `formal_lean_checked=false`. It contains 18 literal cases: all six size-three ideals for nu1 at `a=13` and nu3 at `a=15`; an unequal-row size-five Ferrers ideal for `(nu,a)=(1,19),(3,25)`; and a size-nine cube-plus-axis ideal for `(1,27),(3,45),(1,31),(3,49)`. The last two cases include padding. Every augmented rank exceeds the homogeneous rank by the stated surplus.

It also records 3,654 direct scalar coefficient controls, the exact nu3 homogeneous minor `-42,859,404,288`, its integer left-kernel identity, and the positive dominance margin `283,173,923,666` at exponent four.

One harmless normalization difference is explicit: the JSON lists nu1 coefficients `49/11,-304/11,0`, using a left-kernel vector divided by 11. The geometric proof uses the integer vector `(-60,11,-36,85)` and polynomial `49-304*2**n`. They define the same nonzero scalar detector up to the nonzero factor 11.

These controls corroborate the translation from the symbolic construction to the original equations. The uniform statement for every admissible odd surplus follows from the exact scaling, Ferrers assignment, explicit Vandermonde determinant, generic-open argument, and Borel lemma, not from these finite computations.
