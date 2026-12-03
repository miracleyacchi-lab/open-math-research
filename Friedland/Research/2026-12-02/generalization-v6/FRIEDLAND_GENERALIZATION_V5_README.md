# Friedland Generalization Audit v5 — 2026-12-02 JST

**The Friedland conjecture remains open. This archive contains no new Lean-kernel-accepted proof.**

This is a cumulative, reproducibility-checked archive of the user's December 2 research. It retains all V4 material: square rank bands, prior rectangular marked-pencil constructions, a uniform exact dimension obstruction to disjoint marking, 17 original full-tensor shared-mark GF101 tests, GF103 rechecks, an exact one-shared-mark Hall–Rado equivalence, and full subset-rank finite audits.

**New in V5:** A completely deterministic sparse/Vandermonde formula for *all* rank-one factor triples of the previously open multi-remainder family. For each old indexed point `u=a*G+i`, first factor `x=e_i+(u+1)e_(i+1)+(u+1)^2e_(i+2)` (cyclic first axis), second factor `y_j=(u+1)^j`, third factor the marked n-coordinate block basis/ones. Each shared point uses `x=(1,2,..,a)`, the same Vandermonde second factor, and third coordinates `z_k=(k+1)^v` for shared term number v=1,...,n-s. These integer factors need no randomness. This **candidate** attained full exact GF101 tangent rank in 19 finite formats; the same integer formulas passed five GF103 and two GF1009 further finite tests. A fully reconstructed deterministic `(a,b,c)=(5,7,16)` matrix with r=22 terms has a computed and exhaustively verified GF101 right inverse A(560x616)*B(616x560)=I_560, including all 313600 entries.

`FRIEDLAND_EXPLICIT_SHARED_MARKS_CERTIFICATE_FAMILY_20261202.md` documents the complete candidate and the precise unproved universal determinant condition. `friedland_shared_marks_explicit_generator.py` produces it without sampling. The prior frozen random witness for 5x7x16 is also included as an independent regression, not conflated with the deterministic formula.

Failed controls included intentionally: forcing both first and second factors onto one or two ordinary rational-normal curves generally loses rank; forcing sparse first factors onto a star also fails in tested cases. These are failed *specializations*, not counterexamples to Friedland.

**Critical remaining mathematics**: Prove that the deterministic original full Jacobian has an `abc`-square nonzero minor for every n>=3,t>=1,2<=s<=n-1, or prove generic full rank by the shared-mark residual/Gale/Hall conditions without fixing the coefficient formula. Finite-field tests, however numerous, do not discharge that universally quantified claim.

Source and scope are linked in the GitHub shared ledger, `miracleyacchi-lab/open-math-agents`, branch `research/friedland-shared-ledger`, `diagnostics/FRIEDLAND_SHARED_LEDGER.md` §§10–11, and per-result records F025–F028. Official upstream PR #169348 remains separate.
