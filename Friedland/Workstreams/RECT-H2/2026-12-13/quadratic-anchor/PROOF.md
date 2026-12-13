# Rectangular H2 through the first long dimension 12

[RectSmall.lean](RectSmall.lean) combines the previous unequal-quotient, capacity and single-pole tests. Finite kernel evaluation verifies these alternatives for every nonadjacent allowed pair with $5\le b\le12$ apart from $(12,20)$. The adjacent theorem is used separately. The remaining pair has $r=22$ and 720 tensor coordinates.

## A certificate over quadratic integers

Choose $w\in\mathbb C$ with $w^2+w+1=0$. Each factor has form $x+wy$ with binary vectors $x,y$ of disjoint support. For each arm, let $X,Y,Z$ be the corresponding Jacobian entries at the first bit plane, the second bit plane and their coordinatewise union. The union is also their integer sum because the supports are disjoint. Each entry is the product of two coordinates or zero. Expanding the product gives
$$A+wB=(X-Y)+w(Z-X-2Y).$$
For a variation with coefficient $u+wv$, the two coefficients of its contribution are $Au-Bv$ and $Bu+(A-B)v$. The proof in [FourAction.lean](FourAction.lean) checks the expansion for all three arms.

Consequently the two rows in the doubled integer system reduce modulo two to
$$(X\oplus Y, X\oplus Z),\qquad (X\oplus Z, Y\oplus Z).$$
[FourKernel.lean](FourKernel.lean) identifies every coordinate and proves the kernel implication using the binary elimination theorem. The data include 22 points, 1540 binary rows and 1440 columns. The first 1536 rows suffice. The remaining rows need no pivot. The proof verifies all disjointness and union conditions.

An integer lift of a modular right inverse gives a product of odd determinant. Full rank of the doubled integer system therefore holds over the complex numbers. Given a tensor $T$, solve the doubled system at $(T,0)$ and combine the two variations using $w$. This produces the actual three-arm decomposition. Finally the existing bounded-grid theorem returns the required witnesses with entries in $\{0,\ldots,1440\}$.

[FourLift.lean](FourLift.lean) proves the exact grid statement for $(12,20)$ and combines it with the finite alternatives. Theorem BinaryExtension.to12 has no additional hypothesis. The updated exact_remaining argument only needs the remaining formats with $b\ge13$ outside the previously proved bands and tests. No claim is made about those missing cases.

## Reproduction

Compile the [rectangular prefix](../pole-compression-and-bands/PROOF.md), including Compression and RectBand, then RectSmall.lean. Copy Digits.lean from the [packed arithmetic](../../../SQUARE-H2/2026-12-13/packed-jet-closure) and the seven Bit modules from [the square binary construction](../../../SQUARE-H2/2026-12-13/binary-anchors). These arithmetic modules are independent of either large geometric prefix. Run case.py by absolute path in the build directory. Compile Digits, BitCore, BitLaw, BitData, BitSound, BitProduct, BitJac, BitGroup, Four, FourKernel, FourAction, CaseFour, FourLift and FourAudit. The factors and pivot instructions regenerated exactly. All these sources passed strict compilation with Lean 4.33.1. The seven declaration checks in FourAudit use only propext, Classical.choice and Quot.sound.
