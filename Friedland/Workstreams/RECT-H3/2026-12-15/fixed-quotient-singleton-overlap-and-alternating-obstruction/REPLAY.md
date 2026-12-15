# Replay
Python3 with numpy; prime 1009. Place pinned G49 as sibling h3_g49 and its pinned G41/G39 dependency folders as siblings h3_g41,h3_g39 (see dependencies).
    python h3_g50/check.py
    python h3_g50/acyclic_check.py
    python h3_g50/search.py
    python h3_g50/literal_check.py # unblocked original verification may be slow
    OPENBLAS_NUM_THREADS=2 python h3_g50/fast_literal.py
Compare logs, graphs.json and literal.json. Search is finite regression, not a universal decision procedure. Use sha256sum -c SHA256SUMS in folder.
