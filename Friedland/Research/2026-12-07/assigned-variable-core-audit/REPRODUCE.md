# Reproduce the 2026-12-07 continuation audit

Run commands from the root of this directory. Python 3.12.16, NumPy 2.3.5 and g++ were used. Exact modular ranks are computed over 1009 or 1013. No Lean installation was present for the new proof. Recorded runtimes and absolute original working paths in JSON files are provenance, not prerequisites.

## Integrity before rerunning

    sha256sum -c SHA256SUMS

The manifest covers the delivered source, reports, factors and recorded output, excluding the manifest itself. Rerunning programs can replace logs and timing records; check the original manifest first.

## Most direct verification of the original predicate

Only Python's standard library and a C++17 compiler are needed:

    python3 audit/verify_literal_certificates.py

This compiles the independent original-Jacobian implementation in a temporary directory, checks each preserved factor-file hash, verifies factor dimensions and grid bounds for all positive certificates, and checks the literal three-arm tangent matrix. It imports no reduced-system or NumPy code. Expected final line:

    ALL_13_FULL_JACOBIANS_AND_3_NEGATIVE_CONTROLS_PASS

The 13 positive certificates must have full row rank and executable status0. The three negative controls must have status2: rank24 for one point in format8x9x9, rank26 for four points in format3x3x3 over each prime. These controls are not positive assigned-format certificates.

For one coefficient file directly:

    c++ -O3 -std=c++17 audit/literal_jacobian.cpp -o literal_jacobian
    ./literal_jacobian audit/variable_validation/variable_20_20_h8_1009.txt

The first line of a coefficient file is a m r p. Each subsequent line contains a entries for x, m for y, and m for z. The executable constructs literal tangent columns yz, xz and xy. The matrix displayed in output has am² rows and r(a+2m) columns.

## Reconstruct the new actual one-parameter factors

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -u audit/variable_validation/validate.py

This runs six normalized limits, six actual nonzero-epsilon compressed systems, and six independent original Jacobians. It preserves the same kappa values and the same epsilon curve in the limit and actual tests. Complete powers, ownership vectors, actual slopes, factor coefficients and rank logs are saved in audit/variable_validation/. Its own REPRODUCE.md describes the copied dependencies.

## Uniform-family arithmetic and exact quota feasibility

    python3 audit/family_all_t.py
    python3 audit_divisibility/unbalanced_quota.py
    python3 audit_divisibility/check_divisibility_scope.py

These are finite implementation checks. The proof for every t>=4 is in PROOF.md; it does not follow by extrapolating the 10,000 checked parameters. The divisibility script audits generic corank and the limits of an older fixed-core filter; its old multiples-of-five obstruction is superseded for that family by PROOF.md.

## Replay all 21 earlier commands

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -u audit/replay.py
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -u audit_dynamic_proof/replay_newer.py

The first program invokes16 commands from the four original ZIPs under previous/. These extracted files were preserved unchanged. The second invokes5 commands from exact Git-blob source copies under audit_dynamic_proof/replay_sources/. All21 completed with exit0 in this audit. The16 original-archive stdout files were byte-identical to their archived counterparts.

The generic-overmarked verify run's previous output was split between an interrupted log and a resumed log. This audit compared the new complete stdout against their concatenation; the matching output-part hashes are recorded in audit_dynamic_proof/replay_logs/generic_stitched_match.json. The complete replay output is included.

To recreate the seven earlier full-Jacobian coefficient files from the unchanged original functions:

    OPENBLAS_NUM_THREADS=1 python3 audit/capture_factors.py

This uses a Python profile callback only to copy local arrays returned by the accepted original block solve. It changes no function logic. The independent original-Jacobian verifier then checks the preserved factors.

## Shared-label local model

    OPENBLAS_NUM_THREADS=1 python3 literature_core/verify_shared_core.py
    OPENBLAS_NUM_THREADS=1 python3 literature_core/check_shared_core.py

The first checks the proved local shared-core criterion using actual independent rank-one evaluations in a matrix quotient. The second also tests an explicitly unproved candidate formula; its successful samples do not make that candidate a theorem. The actual global head/tail-to-shared-core transfer remains unproved.

## Proof and provenance

PROOF.md states all assumptions of the arbitrary-core geometric theorem and supplies the uniform-family integer construction. The independent geometric and divisibility audits state their dependencies. sources/ contains pinned copies of the exact assigned parent and the six preceding proofs; SOURCES.json records their original paths and Git blob identities.

The four original ZIP file hashes and integrity observations are in PROVENANCE.json. No dependency cache or compiled binary is part of this deliverable. The new results are not Lean-certified; the successful existing arithmetic CI and its narrow scope are recorded in README.md and PROVENANCE.json.
