# RECT-H2 joint chart diagnostic repair 15

Exact target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2, official blob e14cfa345c4ce68b585750a8d302e50e45d18b4e reread. Canonical proof 2c864453cf1c21eb6a62743121b5834ac26ce89e §§5–6 and 206ad431a75f4703acdeecdc1884b18822918bd3 §§3.1–3.2 reread in full. No new geometry.

Run 49031312190/job 150815722622 at 11a67cf2c97a1b3061ebdad513d3dc1a6bad6d5b passed the separate module build/kernel/axiom stages for 37 of 39 modules (248 distinct axiom audit records). JointEvaluationChart failed at line 26:14, Compl Type, with an unused Fintype J warning in shared_diagonal at line 64; ResidualFactorization blocked. Prior LeftRankOpen repair passed its own checks. These receipts refer to that snapshot, not indiscriminately to later source.

Read base 6de0146a358c558355b14dbcd26f7cca5fed85e6, original source blob f54d5861e19eac43edf9d82f97c00a4fc831ea06. Explicitly coerce the complement of the finite excluded set, typed as Set ℂ, to its subtype in extend_nodes. Move [Fintype J] from the chart section to exists_joint_chart, where it is needed. This does not change the mathematical construction or add any declaration.

Source mapping: extend_nodes preserves given nodes, distinctness and nonzero; shared_diagonal identifies the literal shared diagonal with its alpha scalar test; exists_joint_chart chooses one common actual left/right tuple for both stacked rank and the scalar detector. Dependency: ActualGenericCompletion -> SharedWeightOpen; LeftKernel + SharedWeightOpen -> LeftRankOpen -> JointEvaluationChart -> ResidualFactorization.

Status: repair written, not yet compiled. PaperAssembly.exact_of_paper_gates remains conditional on five geometric gates. Fourier/Hall, free and structured castling, full asymmetric secondary repair, actual Laurent prescription/lifts and all five gates remain incomplete in Lean. Next: inspect new strict chart/residual check, then the actual normal lift of 206ad431 §3.1. Full historical dependency audit pending. No official proof, submission or acceptance.
