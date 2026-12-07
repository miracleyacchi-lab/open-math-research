# Reproduction and audit scope

Run these commands from the extracted artifact directory with Python3, NumPy and SymPy installed:

```bash
python3 root/verify_adaptive_literal.py
python3 literature/check_adaptive_ideals.py
python3 audit/check_quadratic_arithmetic.py
python3 verify_manifest.py
```

The exact scripts and result files are preserved. The root script independently rebuilds radial and mixed-head equations and tests18 finite configurations over the prime field of order1,000,003, including genuine coordinate reassignments, mixed three-dimensional ideals and padding. It also verifies the small rational matrices and3,654 scalar coefficients. The literature script enumerates lower ideals only as a consistency check; the proof treats an arbitrary ideal symbolically. The arithmetic script checks explicit boundary and congruence identities; the manuscript supplies their unbounded proofs.

These programs do not verify the entire arbitrary-dimensional algebraic geometry argument in a formal proof assistant. They check finite certificates and the implementation's agreement with the symbolic proofs. The main proof, separate geometry derivation, general Borel audit, and ceiling audit must be read for the quantified conclusions.

`MANIFEST.json` records every delivered body except itself, with SHA256 and Git blob hashes. `SOURCE_MANIFEST.json` identifies the byte-exact inherited sources and their pinned repository URLs. Source copies retain their historical wording; later scope corrections are stated in the new README, proof and status.
