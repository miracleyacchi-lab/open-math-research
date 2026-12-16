This folder preserves one large vetted Lean file in byte-checked gzip
parts. First restore the original literal source, then use REPLAY.md:
    sha256sum -c PACKED_SHA256
    cat SeedThin10_25_29Data.lean.gz.part-* | gzip -d > SeedThin10_25_29Data.lean
    sha256sum -c SHA256SUMS
