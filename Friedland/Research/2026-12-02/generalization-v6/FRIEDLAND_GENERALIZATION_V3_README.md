# Friedland research V3 (2026-12-02 JST)

**Friedland conjecture not solved. No new Lean kernel acceptance.** This archive extends V2's exact finite computational material and paper-level family arguments with:

- an exact linear-algebra theorem reducing the one-shared-mark case to the finite-subspace Hall–Rado condition;
- exhaustive GF(101) Rado subspace-condition checks for six parameter pairs and 2,978 subsets;
- five additional exact GF(101) original tangent rank certificates at larger n, bringing the shared-mark total to 17 finite formats;
- mathematically rigorous all-parameter dimension obstruction for independent local marking, while the universal shared-mark existence remains open.

Reproduction: `python3 friedland_shared_one_mark_rado_audit.py`, plus `python3 friedland_multi_residue_shared_marks_experiment.py` and the other scripts in V2. Supported input data and logs, dependency versions and SHA-256 checks are in `FRIEDLAND_GENERALIZATION_V3_MANIFEST.json`.

Use the proof levels correctly: algebraic lemma/theorem != computational evidence != Lean kernel acceptance != full Friedland theorem.
