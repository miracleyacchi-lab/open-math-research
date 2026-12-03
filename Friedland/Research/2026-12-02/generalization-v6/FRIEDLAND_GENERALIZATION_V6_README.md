# Friedland generalization — reproducible mathematical research bundle V6

2026-12-02 JST. Source of truth: shared research ledger on GitHub branch research/friedland-shared-ledger and the notes F-023 through F-029.

Contains all 66 V5 files unchanged, plus seven new executable/data/log files for F-029 and this README and cumulative V6 SHA-256 manifest.

F-029: Twelve previously untested deterministic F-028 candidate parameter triples gave full original three-factor tangent Jacobian rank under exact modular elimination: eight larger t configurations and four larger n configurations. Across all F-028 original tests, 31 unique finite tensor formats have exact full modular row rank. The fully deterministic factor formula remains an UNPROVED all-parameter conjectural specialization. No new Lean kernel formalization or original Friedland conjecture proof is claimed.

The standalone verifier requires numpy and numba: python friedland_F028_standalone_exact.py 6 2 2 1009. It regenerates the factor triples and all original tangent entries and computes full modular rank, without accessing any factor data file or random state.

The earlier archive contains conditional paper proofs, finite GF(p) certificates, method-specific dimension obstructions, Hall-Rado reduction, and exact GF(101) AB=I verification for (5,7,16). Different proof statuses are documented in each individual note; do not promote finite computations to universal theorems.
