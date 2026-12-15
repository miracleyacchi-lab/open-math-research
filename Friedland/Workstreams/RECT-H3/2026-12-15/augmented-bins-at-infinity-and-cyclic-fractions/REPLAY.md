# Replay
Python3/numpy; prime 1009. Place pinned G50/G49/G41/G39 folders as siblings h3_g50,h3_g49,h3_g41,h3_g39 as in dependencies.
    python h3_g51/augmented.py --baseline
    python h3_g51/module_small.py
    python h3_g51/quickcheck.py --baseline
    python h3_g51/small_merge_check.py
    OPENBLAS_NUM_THREADS=2 python h3_g51/narrow.py
    python h3_g51/private_check.py
    python h3_g51/probe.py
    python h3_g51/cyclic_pool.py
    python h3_g51/search.py
    python h3_g51/cycle_search.py
    OPENBLAS_NUM_THREADS=2 python h3_g51/literal_check.py
Compare saved logs/graphs; finite probes are regressions not proof. Use sha256sum -c SHA256SUMS.
