Reconstruct the exact original verified archive before applying the original receipt:
    sha256sum -c PACKED_SHA256
    cat Lean.tar.xz.part-* > Lean.tar.xz
    sha256sum -c SHA256SUMS
