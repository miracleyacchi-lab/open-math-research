# Reproduction

Run from the directory containing this file. Python 3 and NumPy are used;
the geometry remainder checker uses exact Python integer polynomial
arithmetic. All source helpers needed by the final scripts are bundled.

```bash
python verify_bundle.py
python geometry/verify_higher_overflow.py
python geometry/verify_one_overflow_bases.py
python root/verify_full_gamma_literal.py
python bands/check_deformation_tail.py
python bands/check_maximal_surplus_corollary.py
python mixed/verify_mixed_audit.py
```

The first command checks the saved snapshot. The next commands reproduce
the mathematical controls. Some scripts record their own source hash;
changing their code intentionally changes that output hash. The final
checks shipped here were generated from the shipped final code. Review
texts refer to their exact frozen proof and implementation versions.

The optional `geometry/explore_star_residual.py` is historical diagnostic
work. Its output includes exploratory configurations and is not needed to
verify the final theorem. The paused restricted-core budget note is also
historical analysis; it is not a global obstruction after the openness proof.

The main proof is in `PROOF.md`, assembled verbatim from the component files
listed in `PROOF_COMPONENTS.json`. Run `python assemble_bundle.py` only when
intentionally rebuilding the manifest and integrated proof from audited
components. This is a packaging operation and cannot certify a changed proof.

No full dense Jacobian at the near-quadratic widths is needed for the
arbitrary-dimension proof. No Lean proof is compiled by these commands.
