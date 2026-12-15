# Reproduction

Run `sha256sum -c SHA256SUMS`, then

```
python3 -B verify_small_junction.py | diff -u small-junction.log -
python3 -B verify_joint_cut.py | diff -u joint-cut.log -
```

These tests verify exact integers and fractions over finite lists, plus finite disjointness graphs. They do not assert tangent rank, genericity, or official validation. For the general results, follow PROOF, AGGREGATE_SHADOW and LOW_JUNCTION against the pinned dependencies.
