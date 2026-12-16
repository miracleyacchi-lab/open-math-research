This packet stores the exact original Lean proofs of the 76 representative
GF(5) blocks used by the (10,92,97;453) GridSpan terminal. The checked
reflection covers the other weights. To restore the sources:

    sha256sum -c PACKED_SHA256
    cat archive.tar.xz.part-* > short-arithmetic.tar.xz
    sha256sum -c ARCHIVE_SHA256
    mkdir restored
    tar -xJf short-arithmetic.tar.xz -C restored
    cd restored/checked-five-mixed-10-92-97
    sha256sum -c SHA256SUMS

The actual tangent-space terminal and the exact short-roster theorem
are in sibling packages. Numerical checks alone are not used as proofs.
