Verify SHA256SUMS. Use pinned Lean 4.33.1 and Mathlib. Reuse exact unchanged
dependency objects; Scalar/DEPS.tsv and Reverse/PinnedSources.tsv state the
needed hashes and locations. Compile one changed module at a time (warnings
as errors) and separately replay with leanchecker -v. The compiler and
kernel receipts are separate, including resource measurements where available.
Reproduce numeric interval proposals with plan_intervals.py on the exact
earlier masks.tsv; no Lean theorem trusts that Python program. The full
official checker must still run for a release.
