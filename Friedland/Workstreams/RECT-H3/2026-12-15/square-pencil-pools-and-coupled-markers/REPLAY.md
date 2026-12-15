# Replay

From this dated directory with Python 3, NumPy and SciPy:

```
sha256sum -c SHA256SUMS
python square_family.py
python check.py
python extra_check.py
python coupled.py
```

The pinned sibling directories `multi-donor-chunks-and-full-windows/` and `subset-pools-supported-markers-and-line/` supply G39 and G41 helper modules. Scratch names `h3_g39`, `h3_g41` are also supported. Run from this directory so the pinned relative imports work.

The four scripts separate exact arithmetic, true local rank tests, literal original tangent rank, and the fixed-size coupled block certificate. `coupled_block.json` is the fixed actual input to the rank assertion; a fresh deterministic run regenerates exactly that file. All calculations are GF1009 except exact integer arithmetic. Every finite field retry is reported. The literal JSON arrays are raw integer factors, not arbitrary random scalar matrices. The proofs over arbitrary parameters are in PROOF.md; the finite samples do not substitute for them. The only fixed-sized certificate used as a proof ingredient is the 5-by-5 local 22+3 rank block in §4.2, where its raw factors and exact verification are included. `check.py`, `extra_check.py`, `coupled.py` also prove the listed literal tangent minors over GF1009 for the saved arrays, via G39's exact radial quotient method.

Ancillary searches (not proof inputs): `python gate.py`, `python order_search.py`. 40,000 and 30,000 random graph trials respectively. The counts refer to successful trials and tested fixed graphs, not all formats, distinct solved dimensions, or an exhaustive comparison with other theorems. The maxflow gate is exact for a specified color assignment; the color heuristics do not enumerate all possible colors. Strict order comparisons refer to this implemented gate.

No numerical progress percentage, extrapolation from samples, or claim of theorem priority is made.
