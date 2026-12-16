# Lossless encoding: checked-zip-12-89-95

The ordinary Lean arithmetic packet consists of the layout, all **87/87**
individual character proofs for 12-89-95, the immutable input/compilation
receipts and their original manifest. The latter's SHA-256 is
`e6a50818726e611cdb43a9b98f611612884becc649a2b7460e46842cc2712216`. The generated source checksums bind the
exact earlier checked modules. No status for a terminal GridSpan proof is
implied here. Its proof and the exact roster reduction are separate packets.

To restore in a clean working directory, use Python 3, NumPy and C++17:

    sha256sum -c SHA256SUMS
    c++ -std=c++17 -O3 fast_inverse.cpp -o fast_inverse
    cp -r archive checked-zip-12-89-95
    OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 direct32.py 12-89-95 checked-zip-12-89-95
    (cd checked-zip-12-89-95 && sha256sum -c ../SOURCE_SHA256 && sha256sum -c SHA256SUMS)

Compare INPUT_SHA256 to the actual imports and use the instructions in
checked-zip-12-89-95/REPLAY.md to repeat the ordinary Lean kernel check. The
untrusted inverse generator is *not* part of the proof. Restored source
hashes and the immutable archive manifest must match before recompilation.
OBJECT_SHA256 only identifies the particular local build. Do not substitute
this record for independent complete dependency replay or LTS acceptance.
