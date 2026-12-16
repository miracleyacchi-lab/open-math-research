# Replay

Use the Lean 4.33.1 binary and the pinned Mathlib release in DEPENDENCIES.md. From this packet, with the compiled Mathlib dependencies on LEAN_PATH:

    sha256sum -c SHA256SUMS
    (cd "$MATHLIB" && sha256sum -c "$PACKET/INPUT_SHA256")
    lean -j1 -M3130 -DwarningAsError=true --root=. -o WideOwners67.olean WideOwners67.lean

MATHLIB and PACKET are absolute paths to the library root and this directory. BINARY_SHA256 records the original local binary, not a portable source dependency. The optional subsequent command, not claimed in this packet, is LEAN_PATH=".:$LEAN_PATH" leanchecker -v WideOwners67.
