# Reproduction

Lean 4.33.1, pinned Mathlib as in DEPENDENCIES.md. Restore the source hashes from wide-owners67 and first-endpoint64, verify INPUT_SHA256, compile their needed modules in dependency order and put those .olean directories on LEAN_PATH. Verify this packet with sha256sum -c SHA256SUMS. Then run one module:

    lean -j1 -M3130 -DwarningAsError=true --root=. -o WideOrdinary68.olean WideOrdinary68.lean

In the recorded environment the already built Mathlib overlay included Mathlib.Algebra.MvPolynomial.PDeriv. Add this overlay to LEAN_PATH before the base Mathlib path if the base cache omits it. The shared execution slot and 4,450,000 kB initial headroom were kept. The hash in BINARY_SHA256 documents the original build, not a portable source artifact.
