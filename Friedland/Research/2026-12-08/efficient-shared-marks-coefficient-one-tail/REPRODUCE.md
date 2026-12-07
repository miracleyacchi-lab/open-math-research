# Reproduction and verification scope

Run these commands from the root of the extracted bundle. Python 3.12, NumPy 2.3.5 and SymPy 1.14.0 were used in the recorded environment.

```bash
python core/verify_efficient_star_gadget.py
python root/verify_efficient_literal.py
python arithmetic/check_core_obstruction.py
python arithmetic/check_coefficient_one_tail.py
python verify_manifest.py
```

The first command replays the exact rational five-slice/two-mark matrices and their certificate. The uniform all-exponent claim is a symbolic sign argument in the proof, not the assertion that a finite exponent loop found no failure.

The second command constructs actual mixed factors, first reserve covectors and pure tails. It calls the immutable original-equation engine in `sources/PREVIOUS_LITERAL_EQUATIONS.py`, replacing only its factor producer. That engine rebuilds radial equations and all four mixed head rows, including both core-tail corrections, and computes exact ranks over GF(1000003). It receives no precomputed detector matrix. One common marked tuple is used for all four ideals of each configuration. Sixteen literal systems are recorded. Their raw rank numbers include the radial variables; they are not the size of the full, much larger a-by-m-by-m tangent matrix.

The two arithmetic commands use exact integers, including all square-root ceilings. The no-go controls and conditional smaller-reserve records do not certify their deliberately unproved detector hypotheses. The optional width-one endpoint table is separate from the primary direct two-parity theorem.

`verify_manifest.py` checks the bytes, SHA256 and Git blob hashes of all listed files. Source files are copied unchanged and their origins are recorded in `SOURCE_MANIFEST.json`. Relative links inside immutable source copies retain their original meanings; use the origin paths and the source index to resolve them. Newly written documents link to the current bundle.

The exact proof concerns arbitrary allowed dimensions and all lower ideals, using nonzero determinant polynomials, irreducible open intersections, projective incidence estimates, and the Borel fixed-point theorem. The finite computations are concrete consistency controls. No Lean or lake executable was available, and no Lean proof or automated acceptance is claimed.
