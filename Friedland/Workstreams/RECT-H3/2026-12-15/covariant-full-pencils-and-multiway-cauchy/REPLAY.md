# Replay

Run from this directory, with NumPy/SciPy, Python 3. Pinned sibling directories rectangular-diagonal-pools-and-pair-splits, subset-pools-supported-markers-and-line and multi-donor-chunks-and-full-windows must be present. Scratch names h3_g43, h3_g41, h3_g39 are also supported.

```
sha256sum -c SHA256SUMS
python covariant.py
python local_split.py
python gates.py
python tagged_search.py
python tagged_check.py
python global_split.py
```

The exact arithmetic and GF1009 rank scripts are regressions; the arbitrary-parameter proofs are in PROOF.md. The covariant script uses actual divided differences and actual full quotient-kernel computations, verifies simultaneous covariance and recomputes kernels after source transformations; small-remainder active-mode projections containing the distinguished coordinate are intentionally not required. local_split.py checks explicit coordinate-block degrees, ordinary rank, multiple Cauchy marker residual minors and independently generic raw local data. tagged_check.py checks exact supported separation and all target ranks and literal original tangent ranks from stored factor arrays. global_split.py checks literal graph rank on unrestricted raw factors, with shared source rows assembled jointly; the optional --large includes the larger four-receiver regression. Large literal tangent checks can take several minutes. The saved raw arrays use integer factors, not invented independent scalar rows.

Arithmetic scan of gates.py counts cases in A=6,8,...,120, 5<=B<=80, A+B-2<C<min((A-1)(B-1),5A). Comparisons exclude success by the specified old star and pair gates only; no claim about all earlier archives. The tag scan uses the same box and compares to the projected cluster gate. Counts are not a solved fraction of H3. No finite check is used as a proof ingredient for growing families.

Archived global_verified.log is the completed prefix of three graph/all-high checks. The optional larger run and the two larger original-tangent replays were still running at the documentation cutoff; no uncompleted check is claimed. The independently generated literal_small.json arrays are from normalized checks; their original tangent ranks may be replayed using:

```
python -c 'from global_split import *; [verify(w) for w in json.loads(Path("literal_small.json").read_text())]'
```

The small tagged literal full rank is completed and recorded in tagged_check.log.
