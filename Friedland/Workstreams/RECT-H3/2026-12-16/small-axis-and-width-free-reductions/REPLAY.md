# Reviewer replay

    sha256sum -c SHA256SUMS
    python3 spine.py | diff -u spine.log -
    python3 two_free_offsets.py | diff -u two_free_offsets.log -
    node transport.js | diff -u transport.log -
    node fifth.js | diff -u fifth.log -
    OPENBLAS_NUM_THREADS=1 python3 finite_windows.py | diff -u finite_windows.log -
    OPENBLAS_NUM_THREADS=1 python3 raw_replay.py | diff -u raw_replay.log -

Spine and transport replays check exact scalar or integer arithmetic only. The finite-window replay requires NumPy. For an uncovered format, select the first c third factors as a coordinate basis and the other third factors from the listed seeded generator. Exact elimination first forms the annihilator W of the marked radials and the actual pair conormal spaces K_i in W. The first c independent third factors force the unknown columns into those K_i; the remaining third factors force the displayed block constraints on them. A full column rank therefore certifies surjectivity of the original tangent matrix, not a relaxed proxy. Reduction mod 1009 certifies a nonzero minor in characteristic zero, and interpolation gives the official integer witness. raw_replay.py verifies the literal full matrix in one of the formats without compression.

The source sieve is a frozen copy of the previous published sufficiency catalogue; its failure to match a triple is not evidence of a counterexample. The case counts can overlap prior proofs not included in that catalogue. None of this finite replay is substituted for the uniform proof of FIRST_1000.md or the other symbolic theorems.
