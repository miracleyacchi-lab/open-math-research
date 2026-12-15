# Reproduce the exact checks

Run from this directory. Use Python 3 without -O, Node.js, and NumPy for the actual modular witness routines. The two fixed scripts for HIGHER and POLES use only the standard library; see imports.

```sh
sha256sum -c SHA256SUMS
node a5-gates.js > /tmp/rect-a5-gates.log
cmp a5-gates.log /tmp/rect-a5-gates.log
OPENBLAS_NUM_THREADS=2 python3 a5-certs.py > /tmp/rect-a5-certs.log
cmp a5-certs.log /tmp/rect-a5-certs.log
python3 higher.py > /tmp/rect-higher.log
cmp higher.log /tmp/rect-higher.log
python3 poles.py > /tmp/rect-poles.log
cmp poles.log /tmp/rect-poles.log
python3 torus-check.py > /tmp/rect-torus-check.log
cmp torus-check.log /tmp/rect-torus-check.log
```

FIVE uses a scalar gate replay and 29 actual tangent certificates mod 1009; both were independently repeated. HIGHER's exact integer pass chooses parameters for its proved gates. POLES computes only its two finite auxiliary witnesses; it does not sample ambient H3 instances. The axis-integration argument has no new finite computational premise; torus-check.py redundantly checks the rational comparison rows.
