Python3/numpy; p=1009. Put G51,G50,G49,G41,G39 code folders alongside h3_g52, as in G51/G49 replay. Execute:
    OPENBLAS_NUM_THREADS=2 python h3_g52/plancheck.py
    OPENBLAS_NUM_THREADS=2 python h3_g52/check.py
    OPENBLAS_NUM_THREADS=2 python h3_g52/tokens.py
    OPENBLAS_NUM_THREADS=2 python h3_g52/odd_pair.py
    OPENBLAS_NUM_THREADS=2 python h3_g52/odd_cycle.py
    OPENBLAS_NUM_THREADS=2 python h3_g52/odd_ordinary.py
Compare plan.log,check.log,tokens.log,odd_pair.log,odd_cycle.log,odd_ordinary.log. Exact rank, including G50 fast block elimination where all binary64 dot products are small integer sums (<2^53). Hash files with sha256sum -c SHA256SUMS from this folder. These are regression examples, not global H3 witness counts.
