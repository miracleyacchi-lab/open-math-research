# Replay

    sha256sum -c SHA256SUMS
    OPENBLAS_NUM_THREADS=1 python3 block.py
    OPENBLAS_NUM_THREADS=1 python3 actual_witnesses.py | diff -u actual_witnesses.log -
    OPENBLAS_NUM_THREADS=1 python3 anchor_witnesses.py | diff -u anchor_witnesses.log -

The matrix tests use NumPy. The large row reduction uses binary64 as exact integer storage: after reduction each operand is in the field range, the largest panel dot product has at most 256 terms, and the integer sums and subtractions remain below 2^53; no numerical rank threshold is used. The integer replay uses the fixed-seed PCG64 generator and works mod 1009. A full rank of the compressed actual-pair Gale system implies a nonzero integral minor of the literal tangent matrix; see the pinned earlier proof of the compression. The 720 exact block comparisons are an arithmetic control, not a general rank theorem. Neither the smaller cutoff nor the two paper strips is inferred from these computations.
