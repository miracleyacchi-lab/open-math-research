# Replay

From this dated workstream directory with Python 3 and NumPy:

```
sha256sum -c SHA256SUMS
python applications.py
python check.py
python graph_check.py
python line_check.py
```

`check.py` and `graph_check.py` deterministically regenerate `literal.json` and `literal_salvage.json` then verify their integer factor arrays by exact GF1009 tangent elimination. Subset and pool matrices are obtained from genuine middle-factor kernels and full-pivot left kernels, not a free random scalar rank matrix. The pool checks verify explicit middle transformations, corresponding full quotient changes, preserved normalization kernels, and rotated partial covectors before mixing shared directions. Marker checks explicitly isolate every supported contribution with a right inverse of the actual left-kernel coordinate map. Line checks test the vector span prior to third contraction. All arbitrary-parameter conclusions are established by PROOF.md, not by extrapolation from logs.

Scripts import the pinned G39 `local.py`, `literal.py`, `packing.py`, `explore.py` via sibling `multi-donor-chunks-and-full-windows/` (or scratch `../h3_g39`). The arithmetic routines `improved.py` and `markers.py` are sufficient test gates with maximum chunks and old line conditions for regression, not an exact solver for all feasible allocations. In particular when d_eff=2 a zero chunk may outperform the maximum-chunk heuristic, and an unused derivative-free partial source can instead be treated as ordinary. Therefore a failed search or a successful comparison with the recorded fixed-graph gate is not a proof of novelty across optimized graphs or other theorems.

Exploratory replays: `python markers.py`; `python -c 'from markers import scan;scan()'`; `python search.py`; `python line_search.py`. `anneal2.py` was stopped intentionally after >12,000 trials and `anneal2.log`/`pool_examples.json` record the partial run. All three reported pool-only arithmetic comparisons there used zero derivative dimensions in the critical pool; no strict global result against optimized ordinary use is inferred. These exploration files are ancillary, not proof inputs. `line_search.log` reports no uniform-window examples in its restricted search; G41D's proof is independent of such examples.
