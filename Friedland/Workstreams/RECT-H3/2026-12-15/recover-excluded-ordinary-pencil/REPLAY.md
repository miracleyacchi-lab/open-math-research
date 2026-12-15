# Replay

From this directory under the RECT-H3 dated workstream, with Python 3 and NumPy installed:

```
sha256sum -c SHA256SUMS
python check.py
python anneal.py
```

The code imports `local.py`, `literal.py`, `packing.py` and `explore.py` from sibling `multi-donor-chunks-and-full-windows/` (the pinned G39 directory); in the local scratch layout it can use `../h3_g39/`. `check.py` deterministically regenerates `literal.json` with the two actual perturbed rank-one owner arrays, and rechecks exact full tangent rank GF(1009). The conditional pencil sample tests are exact quadratic coefficient tests on the kernel bases, but only finitely many test W are sampled; the paper incidence argument is needed for all W. The normalized graph calculation tests the literal full columns and their common left kernel from actual middle factors, then all partial and recovered ordinary rows in target third quotients. `anneal.py` is heuristic with finite sample seed; its positive outcomes are exact integer capacity checks, while nonattainment by search proves nothing. It compares with three prescribed uniform word patterns from G39 `find`, not all possible earlier proofs. The abandoned variable-adjacent-window search is not an asserted result.
