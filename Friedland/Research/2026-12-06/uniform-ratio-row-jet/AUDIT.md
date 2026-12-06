# Audit and reproduction
Target Arxiv.0805.3777.isGenericRank_of_le_critical. No original proof claimed. Start ledger c63de9041a760fb07d83fe9be414613e83872afe. Previous workflow run 47638904627 cancelled at build/kernel/axiom-audit step, not successful. New Lean candidate is only arithmetic. No local lean/lake.
Commands: OPENBLAS_NUM_THREADS=1 python -u verify.py ; OPENBLAS_NUM_THREADS=1 python -u arms_check.py (numpy, numba, networkx).
Each GF1009 and GF1013: 110/110 small pure bases, 13/13 first-jet examples, 6/6 actual mixed-arm growth, global exact compressed ranks 720 and 864. 760 bounded integral flow checks. Finite small bases used in theorem; other tests corroborate unbounded flow/arm arguments. No full literal original tensor Jacobian this round. Remote PROOF.md is a compact restatement of full local proof; not byte-identical. All four executed code/log Git blobs match the local files; Lean candidate also matches.
SHA256 of executed artifacts:
d2fba9f5f331fdadb1540e598e4710dbe981eb5af273e6c5e651a5003a2470af  verify.py
04b734c9b1aa1cb5019e042b65c0ccdb2d6d124e28db13c5a3641c2721848d01  verify.log
0005dc7fe753b3919db06e627ad6cd9f77f53262d7fb47b7db55cf6ea3bc1a91  arms_check.py
a4c8d4c1cec809e340a5c3be5acb2d32486c3e15665e9b7760e2bca74e282b66  arms_check.log
9a3f932d3e9534a0d75b3e5c14b891bac3f5b0e4f0e9aa748c304516a810deaa  UniformRatioFlowArithmetic.lean
Full local PROOF.md SHA256 ecc8b2e1f885d493ac0dcaa08dd26769bca856ff36672e1609263d5d54e89b07. Remote compact PROOF blob 46a37b98270da5f3e5282a5f90966c401300cfd5.
No official submission, no old-repository write. Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean v4.33.1 as prescribed in VERIFICATION.md. Run active root with lake build --wfail and lake env leanchecker ResearchVerification; check workflow audit (allowed propext, Classical.choice, Quot.sound). Results not presumed.
