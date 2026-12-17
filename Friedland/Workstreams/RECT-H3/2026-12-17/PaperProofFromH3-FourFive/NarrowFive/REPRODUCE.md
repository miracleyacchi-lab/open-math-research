# Reproduce the exact strict-window endpoint result
Use the indicated fixed baseline files (460ee160).
1. python3 -B selection.py > SELECTION.log
2. OPENBLAS_NUM_THREADS=1 python3 -B replay.py > REPLAY.log
3. python3 -B verify.py > VERIFY.log

RANK-REQUESTS.json is the exact slice of the original catalogue
used by the backward route and derived without any matrix work.
Pass criterion is decoded equality of all ranks and matrix sizes
at each pinned seed, not only a number of successes.
