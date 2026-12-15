# Replay
Python 3, numpy, scipy (sample scheduling only). Arithmetic checks:
    python h3_g53/transport.py
    python h3_g53/cuts_probe.py
For finite rank checks, copy pinned G39, G41, G49, G50 folders as siblings named h3_g39, h3_g41, h3_g49, h3_g50, as listed in DEPENDENCIES.md. From parent:
    OPENBLAS_NUM_THREADS=1 python h3_g53/lane.py
The MILP only proposes sample schedules, then exact integer assertions check them. GF(1009) ranks use modular elimination; G50 fast_literal.py uses exact binary64 integer BLAS block products with bounds below 2^53. literal.json stores complete original owner vectors for all 11 normalized witnesses; lane.log verifies original full rank for the first seven and last two. To verify these stored certificates without MILP:
    python - <<'PY'
    import sys,json
    sys.path.insert(0,'h3_g50')
    from fast_literal import verify
    w=json.load(open('h3_g53/literal.json'))
    for x in w[:7]+w[-2:]: verify(x)
    PY
Run sha256sum -c SHA256SUMS from G53. Finite counts are checks only, not the universal proof. Depending on solver version, regenerated schedules may differ.
