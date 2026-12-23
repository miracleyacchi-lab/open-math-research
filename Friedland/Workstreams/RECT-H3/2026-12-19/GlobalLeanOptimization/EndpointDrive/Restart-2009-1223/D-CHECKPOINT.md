# D: post-restart odd seed and all-width tail
P50 113 cuts unchanged; no official PR or submission.
15 newly accepted modules (strict / named axiom audit / independent leanchecker). All 67 original certificate rows ×4 tested; no duplicate computation of first 36 accepted rows.
- RectangularH3.QuotientBinary.seed_6_21_22 : GridSpan 6 21 22 59.
- RectangularH3.WidthStep.grid_six_short_one_tail1716 {b : ℕ} (hb : 20 ≤ b) : GridSpan 6 b (b+1) (expected 6 b (b+1)).
- RectangularH3.Backwards107.valid_six_short_one_tail2009: original Strict and hit a=6 ∧ 20≤b ∧ c=b+1 imply actual GridSpan.
- early_leaf_without_six_short_one_tail_iff2009: arbitrary Q retained exactly; no additional Cap; real early-leaf elimination.
The new delta archive D-odd-2009-accepted.tar.gz SHA256 a07732bc6fc4f5f9f0c15d8eed9c3229b025ab7fee27f3409abcf8c1deb33ec7 includes literal Lean source, audit lists, objects, metrics, raw kernel logs, receipts, generator, original witness and input provenance. Restore test in a separate directory: all 116 listed files exact. The full official six-input consumer awaits verification; this is not a new official cut. Base commit and original proof archive locators are inside.
