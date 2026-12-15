# Replay

Run `sha256sum -c SHA256SUMS` and `node coupled-module.js | diff -u coupled-module.log -`.
For the bounded checks use Python 3 with NumPy 2.3.5 and set
`OPENBLAS_NUM_THREADS=1`. In each of the directories `d8/` and `d9/`,
run `python3 gates.py | diff -u gates.log -` and
`python3 check.py | diff -u check.log -`.
The latter are exact finite-field ranks of actual-pair/Gale
constructions; the seeds determine the arrays. The module script
does not compute finite ranks of arbitrary tensor shapes.
