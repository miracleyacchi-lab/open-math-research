# Reproduction and evidence levels

2026-12-08 JST. Run commands from this bundle's root. The recorded environment
is Python 3.12.16, NumPy 2.3.5, and SymPy 1.14.0; see `ENVIRONMENT.json`.
The commands use exact modular or integer arithmetic. They do not require
approximating the roots of `T^a+T-1` used in the infinite proof.

## Integrity before execution

```bash
python verify_bundle.py
```

This checks the size, SHA256 and Git blob of every manifest entry, the unchanged
repository source copies, the fixed proof targets named by reviews, and the
verbatim components of `PROOF.md`. It checks file integrity, not the truth of
the mathematical arguments.

## Boundary theorem: finite proof bases and original equations

```bash
OPENBLAS_NUM_THREADS=1 python boundary/verify_all_odd_small_bases.py
OPENBLAS_NUM_THREADS=1 python audit/replay_boundary_certificates.py
OPENBLAS_NUM_THREADS=1 python boundary/verify_literal_boundary.py
OPENBLAS_NUM_THREADS=1 python joint/boundary_literal/verify_pure_c_boundary.py
python root/check_boundary_arithmetic.py
```

The finite proof bases comprise 398 exact nonzero minors over GF1000003 for
the twelve odd dimensions 9 through 31. The random integer entries are fixed
by recorded seeds, the final annihilator coordinates are solved rationally,
and every denominator is nonzero modulo the prime. Thus a nonzero modular
minor certifies a nonzero rational minor. Each record gives selected rows,
determinant and factor/matrix hash. All 398 recorded cases succeeded at the
first specialization. The main researcher reran the generator; an independent
reviewer replayed every certificate with a separate driver using the same
construction functions. That replay is not a separate implementation of the
original radial equations.

The two literal checks supply that additional implementation distinction:
12 original radial/mixed systems, and 8 complementary pure-C or adjacent
two-first-index systems through an unchanged prior original-equation engine.
The latter adapter changes only the residual shape assertion from square to
gamma-by-rho. No predicted Schur matrix is supplied to either literal rank
construction. The main researcher reran both. These controls support the
formula audit; the proof for every odd dimension at least 33 is the symbolic
incidence argument.

The integer script checks 505 first dimensions, including dimensions greater
than one million, and both sides of the exact critical-count endpoint changes.
These checks do not substitute for the displayed algebra proving all dimensions.

## Auxiliary normal geometry

```bash
OPENBLAS_NUM_THREADS=1 python joint/verify_hyperplane_pooling.py
OPENBLAS_NUM_THREADS=1 python audit/verify_normal_batch.py
python joint/check_fixed_pair_obstruction.py
```

The hyperplane author executed 46 actual-factor systems, 650 reduced prefix
ranks, 10 separately constructed original derivative systems with 100 prefix
ranks, and 500 family arithmetic checks. One failed finite-field specialization
is retained along with the successful retry. The normal-batch author executed
220 literal normal systems, 758 batch ranks, and 20 corank-one derivative
fixtures, with no retries. The main researcher read these proofs and independent
reviews; those two larger suites were not rerun by the main researcher.
The fixed-pair obstruction's 1000 integer width checks were rerun by the main
researcher.

The update in `joint/DENSE_NORMAL_UPDATE.md` distinguishes these proofs from
the prior, stronger normal-restriction endpoint theorem and explains why a
concurrent prior differential-indexing correction does not affect this
bundle's literal normal-system checkers. The historical corrected differential
fixtures and older all-width certificate suites are not counted as new tests
or claimed as reexecuted in this continuation.

## Files and scope

Each script writes its JSON beside itself. Deterministic mathematical outputs
should reproduce; logs are retained records and are not automatically replaced
by commands without redirection. Interpreter-version differences may change
serialization or random-number details, so retain the supplied environment
and compare the recorded seed/minor entries when diagnosing a mismatch.

The preliminary `boundary/verify_cyclic_boundary.py` and its six certificates
are retained as explicitly superseded exploratory work. They are not needed
for the all-odd theorem or included in its 398-case count.

`SOURCE_INDEX.md`, `SOURCE_MANIFEST.json`, and `boundary/PATH_RESOLUTION.md`
resolve current and inherited references to exact unchanged source copies.
`HISTORY_INDEX.md` indexes the starting ledger; indexing is not an independent
reproof of all archived entries. The later concurrent source comparison is
preserved separately.

No Lean or Lake executable was available in this environment. There is no new
geometric Lean proof, official checker run, formal submission or acceptance.
The supplied old `.lean` file is the exact assigned context, not a proof of
the remaining parent. A successful integrity or finite-matrix check does not
change that status.

## Rebuilding the combined document and archive

```bash
python assemble_bundle.py
python verify_bundle.py
```

The assembler checks fixed component hashes before generating the combined
proof, source index, manifest and ZIP. It does not modify the fixed components
or reviews. The ZIP is written next to the bundle directory. Its contents are
the complete manifest-listed bundle and the manifest itself; the archive is
excluded from its own manifest.
