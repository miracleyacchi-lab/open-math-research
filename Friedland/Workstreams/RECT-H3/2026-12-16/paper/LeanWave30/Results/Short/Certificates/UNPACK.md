The split compressed archive stores the unchanged 32 checked character
proofs and one array/layout module for the format (12,62,65;353).
Their GridSpan terminal is in the sibling Twelve62_65Grid packet.

    sha256sum -c PACKED_SHA256
    cat archive.tar.xz.part-* > short-arithmetic.tar.xz
    sha256sum -c ARCHIVE_SHA256
    mkdir restored
    tar -xJf short-arithmetic.tar.xz -C restored
    cd restored/checked-five-12-62-65
    sha256sum -c SHA256SUMS

Use the original replay order and pinned earlier imports. Arithmetic-only
certificates for other shapes are not claims of a closed Lean endpoint.
