# Reproduction

Run from this directory:
```
sha256sum -c SHA256SUMS
python3 flag-check.py | diff -u flag-check.log -
python3 plane-check.py | diff -u plane-check.log -
python3 strip-check.py | diff -u strip-check.log -
```
These are exact finite-field tests of abstract flags and exact finite arithmetic controls only. They are not actual tangent witnesses and are not extrapolated. The all-rank strips use the characteristic-zero dimension and movement arguments in the papers, followed by polynomial interpolation; reproduction of their proofs is by checking those arguments against the pinned dependencies.
