# Rectangular H3 Lean verification — Wave 22

Based on Wave21 bb0eb2241282f789a916e017e03fd1bcde1dfe3c. This is verified partial progress; no arbitrary-format proof or official checker acceptance is claimed.

- **Variable three-plane head:** actual three-plane tangent geometry now accepts an arbitrary Steiner triple design with the stated order and cost assumptions. Its exact pair count, binary projective designs, and unbounded perfect family are proved and independently replayed. Binary head orders are 2^(2k+3)−1, k≥0, so seven is no longer fixed.
- **Arithmetic selector:** the largest permitted odd binary exponent is obtained from log2(cap+1), lowering an even exponent by one. The slot cap is min(a,b,floor(r/(c/3))). The checked theorem uses arbitrary exterior residues by charging the stated small remainder cost; no charge is needed when the two residues total at most two. The selector considers all three orientations and is sufficient, not a characterization of H3.
- **Middle lower list:** 21 previously uncounted actual mask proofs (15 arbitrary masks and 6 clipped masks) reduce the exact Wave21 list from 171 to 150, taking its fixed named-route aggregate to 26,280/26,430. This is not an all-dimensions count.
- **Short axis 11:** the literal (11,11,12;46) certificate passed all 75 rows. At c=b+1 and odd b, intervals 11–19 and 39–67 are proved. The complete remaining parity class is equivalent to the four explicit seeds 21,27,69,215. The full eleven-row small list is 57 rather than 58.
- **Verification infrastructure:** any positive coordinate-window width, with a truncated final block, now yields an exact theorem about the original quotient certificate. The standalone endpoint plateau lemma avoids checking each intermediate rank separately.
- **Seven-row:** actual weak owner13 (fourteenth owner) now independently passed on the literal projected matrices without requiring a separately computed section identity. This is not the whole (7,39,40) witness.
- **First axis 4:** `RectangularH3.OneSided.Many.Unary.third_gap_all` proves every strict `(4,b,b+5)`. The new offset-one construction fills the previous exceptional residue, using actual weighted tangent rows.
- **First axis 12:** at even b and c=b+3, unconditional intervals b=14–16 and 40–60 and exact six-seed equivalence b=12,18,22,28,62,130 (before any separate new literal terminal). This is not the whole twelve-row branch.
- **Head 13:** a cyclic Steiner design and its tangent construction also passed independent replay. The binary selector does not silently count this non-binary head.
- **Exact integration:** `official_target_iff_steiner22` removes the checked expanded binary cases from narrow, near and long branches of the previous official reduction. This is an equivalence to still-open obligations.
- The independent mid replay checks both endpoints of the roster reduction and the clipping comparison. The 150 remaining keys belong only to the exact named middle-lower list.
