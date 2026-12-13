# Thirteen finite anchors and the exact remaining statement

This development continues [the earlier geometry](../packed-jet-closure/PROOF.md). It uses the original tangent definition, the modular right-inverse lift and the width-two induction. The new factors have entries zero or one. They supply an alternative witness on each of the 13 indicated formats. They impose no changes on the grid or rank in the registered statement.

## Verified range

| First dimension | New literal widths | Unconditional interval |
|---:|---|---|
| 8 | 9, 10, 15, 16 | 8 through 32 |
| 9 | 9, 10, 11, 12, 15 | 9 through 17 |
| 10 | 10 | 10 through 15 |
| 11 | 11, 12 | 11 through 14 |
| 12 | 12 | 12 through 13 |

The theorem in [Smaller.lean](Smaller.lean) states an equivalence. Exact H2 implies each of the 94 pending claims because their parameters satisfy the hypotheses. Conversely these 94 claims and the 13 new witnesses cover the entire 107-entry table. The previous geometry completes the implication. The array pending consists of indices into the original 107-entry array, avoiding a second set of geometric definitions. The theorem sizes checks that each remaining value of $am^2$ exceeds 2048.

[Windows.lean](Windows.lean) proves the intervals. For the current width only an earlier anchor of the same parity with cumulative rank increase exactly $a$ per step can matter. The finite comparisons in start_bound put every pending anchor in its axis at or beyond the first omitted width in the table. The 38 exceptional pairs in the other theorem all have first dimension at least 14 and lie outside these intervals.

## What the kernel checks

Write $w=am^2$. The three arms of each point provide binary row words of width $w$, with the coordinates ordered as in the original tangent. [BitProduct.lean](BitProduct.lean) proves that spacing bits by the correct stride and multiplying the resulting words yields precisely the desired tensor product. [BitJac.lean](BitJac.lean) identifies its coefficient at every flattened index. There is a single coefficient array for all three arms.

The elimination in [BitCore.lean](BitCore.lean) concatenates the rows. A mask with one bit at the start of each row selects which rows have a nonzero entry at the designated pivot coordinate. Multiplication by the pivot row places disjoint copies in exactly those rows. XOR performs addition in the binary field. [BitLaw.lean](BitLaw.lean) verifies these statements including the absence of carries. A skipped row imposes no further condition and can only weaken the certificate. To accept, every used pivot must be nonzero and every coordinate must eventually be marked. [BitSound.lean](BitSound.lean) proves by reverse induction that every vector in the kernel is zero. [BitGroup.lean](BitGroup.lean) proves that packing by point groups leaves this test unchanged.

[LiftTwo.lean](LiftTwo.lean) specializes the previous modular right-inverse argument to 2. The integer product with a lifted right inverse has odd determinant and is therefore invertible over the complex numbers. The indexing equivalences give the original three-arm expression. Each 0 or 1 is explicitly placed in the required finite grid before quantifying over the tensor.

## Reproduction

Start from the checked build directory through Finite. Copy the Lean sources from this directory, run anchors.py from inside the build directory with Python 3, and compile in this order with the same strict flags as before.

1. BitCore, BitLaw, BitData, BitSound, BitProduct, BitJac, BitGroup, LiftTwo.
2. Each generated CheckBin file in a separate process. The largest direct certificate needs several GiB of memory.
3. Smaller, SmallerAudit, Windows, WinAudit.

Each of the 13 regenerated sources was compared byte for byte with the compiled input. SmallerAudit and WinAudit check 21 declarations. The independent Python generator only finds possible factors and pivot coordinates. Kernel evaluation checks the data. Source-size and upstream time limits are separate from these local results. This directory contains a partial proof.
