The archive stores exact checked Lean sources and their original per-packet
logs and SHA manifests for five individual endpoints. No generated
arithmetic term was modified to make this archive. The loose short-roster
files above consume their named terminal theorems.

    sha256sum -c PACKED_SHA256
    cat archive.tar.xz.part-* > short-certificates.tar.xz
    sha256sum -c ARCHIVE_SHA256
    mkdir restored
    tar -xJf short-certificates.tar.xz -C restored
    for d in restored/*; do (cd "$d" && sha256sum -c SHA256SUMS) || exit; done

Rebuild each restored packet with its own ORDER/REPLAY file and the pinned
imports before replaying its terminal independently. The separately stored
five-tools arithmetic inputs are explicitly not a proof of any remaining
endpoint without checked Lean weight and terminal modules.
