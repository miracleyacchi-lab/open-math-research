# Reproduction and interpretation

Use Python 3.12 with NumPy and SymPy; exact versions are recorded in ENVIRONMENT.json. No local Lean/lake installation is available in this run.

From this bundle directory:

```bash
python root/verify_compressed_literal.py
python root/verify_dependent_core.py
python arithmetic/verify_continuation.py
python verify_manifest.py
```

The first verifier independently constructs original radial and mixed-head equations over GF(1000003). It does not import a precomputed Schur matrix or kernel. Both core-tail correction terms are retained. It checks 18 actual systems, including mixed Ferrers diagrams, each axis ideal, padding, and the four relaxed-core boundary cases. The fixed scalar gadget matrices and minors are also checked over the rationals. The raw finite-field factors and residual matrices are saved in root/COMPRESSED_LITERAL_CHECKS.json.

The second verifier builds original central tangent columns and the three lists of actual pair products. Its five finite cases include two constructions with dependent first vectors and the a17,a21,a23 small-core repairs. Actual factor arrays, primes and exact ranks are saved in root/DEPENDENT_CORE_CHECKS.json. These controls substantiate the new sector calculation; they do not replace its arbitrary-dimension proof.

The arithmetic verifier checks20 exact tail endpoint cases and7 divisibility/forward-interval cases. Its four graph configurations at1009 and1013 check92 original full-tangent/first-arm prefix ranks. The symbolic construction proves the all-dimension and all-prefix assertions; finite controls are not extrapolated.

MANIFEST.json records byte counts, SHA256 and Git blob hashes for all delivered files except itself. Source records are additionally pinned in SOURCE_MANIFEST.json. Running the verifiers may regenerate evidence JSON; any intentional edit should be followed by a fresh manifest, rather than interpreting a changed hash as a mathematical failure.

Research status is recorded in RESEARCH_STATUS.json. A successful Python check is not a Lean verification, an official submission, or acceptance of the original assigned parent.
