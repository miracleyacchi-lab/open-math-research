# Reproduction

Run `sha256sum -c SHA256SUMS`; then `python3 -B exact-check.py | diff -u exact-check.log -`.
This checks exact floor/ceiling budgets at finite endpoints and a finite set of symbolic normalized Fourier slot dependencies, not full actual tangent matrices or infinite-dimensional closure. The general rank arguments are the attached mathematical proofs.

For two additional author-executed normalized GF replays (not full
tangent ranks), with NumPy and OPENBLAS_NUM_THREADS=1, run:
  python3 -B wide-normalized.py | diff -u wide-normalized.log -
  python3 -B many-normalized.py | diff -u many-normalized.log -
