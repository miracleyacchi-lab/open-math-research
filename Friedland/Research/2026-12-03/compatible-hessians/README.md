# Compatible Hessians — research checkpoint

- `THEOREM.md`: mathematical proof and scope; original conjecture remains open.
- `bounds.py`, `scan.py`, `scan.json`, `scan.log`, `examples.log`: exact integer comparisons and candidate enumeration.
- `certify.py`, `rank_helpers.py`, witness `.npz` arrays and execution logs: finite-field lower-rank certificates and replays. Requires numpy and numba. The code uses no network access.
- `CompatibleHessianArithmetic.lean`: arithmetic supplement ONLY; no sorry/admit or added axioms. Compilation not verified. `check_lean.sh` runs from an existing compatible Lean/Mathlib project; local attempt recorded in lean.log.

Reproduce from this directory:
```
python scan.py
python certify.py regress
python certify.py replay 0 1009
python certify.py replay 0 1013
```
`python certify.py witness 0 1009` and the analogous 1013 command regenerate the saved witnesses deterministically. The replay is the preferred check of the supplied arrays. The rank calculations certify the first 142 tangents; Section 6 of the mathematical note supplies the final-term argument. All tests are finite and do not establish a universal proof.
