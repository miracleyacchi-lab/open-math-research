Exact source archive for the 43 checked arithmetic weights in (12,69,70;389).
The actual independently specified Lean grid theorem is in Twelve69Grid.
    sha256sum -c PACKED_SHA256
    cat archive.tar.xz.part-* > short69.tar.xz
    sha256sum -c ARCHIVE_SHA256
    mkdir restored
    tar -xJf short69.tar.xz -C restored
    (cd restored/checked-zip-12-69-70 && sha256sum -c SHA256SUMS)
