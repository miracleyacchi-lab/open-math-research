# Exact replay

Run in this directory using Node.js, Python 3 with assertions enabled, and NumPy.

```sh
sha256sum -c SHA256SUMS
node small-gates.js > /tmp/six-small-gates.log
cmp small-gates.log /tmp/six-small-gates.log
python3 check-lists.py
OPENBLAS_NUM_THREADS=2 python3 gap_cluster.py > /tmp/six-gap.log
cmp gap_cluster.log /tmp/six-gap.log
OPENBLAS_NUM_THREADS=2 python3 joint.py > /tmp/six-joint.log
cmp joint.log /tmp/six-joint.log
```

The first check selects sufficient integer gates. GAP's replay certifies the exact local ranks behind the genuine cluster construction, and the joint script verifies the last two normalized tangent ranks modulo 1009. Separate independent replays match the logs. No full-dimensional rank assertion for unlimited b is inferred from the finite checks alone.
