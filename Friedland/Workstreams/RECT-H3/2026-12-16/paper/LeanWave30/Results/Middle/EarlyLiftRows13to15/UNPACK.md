Before the packet's SHA256SUMS/REPLAY commands, reconstruct its exact original archive:
    sha256sum -c PACKED_SHA256
    cat Lean.tar.xz.part-* > Lean.tar.xz
    sha256sum -c SHA256SUMS
