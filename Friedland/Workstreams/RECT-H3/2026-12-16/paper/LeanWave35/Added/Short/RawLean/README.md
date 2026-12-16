These are the 88 actual Lean source files behind (12,89,95)
(layout and all 87 checked proof degrees), losslessly packed.
The separate sibling Grid packet contains the actual final witness.

    sha256sum -c SHA256.parts
    cat Lean.tar.xz.part-* > Lean.tar.xz
    sha256sum -c SHA256.archive
    tar -xJf Lean.tar.xz
    sha256sum -c SOURCE_SHA256

See sibling short-zip89-full34 for hashes, compilation logs,
deterministic regeneration, dependencies and serial replay.
