# Reproduction and formalization status

Use existing pinned checkout of miracleyacchi-lab/open-math-research main. Do not fetch or write the old submission repository for this report. With Python 3 and SymPy, run `bash RUN.sh` in the extracted archive. The original proof is PROOF.md. The independent controls are not official H2 proofs.

In the new repository, the active module is ResearchVerification/Erdos1052/CircularPacketArithmetic.lean. Lean version leanprover/lean4:v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. With that environment already installed, run from the repository root:

```bash
lake build --wfail
lake env leanchecker ResearchVerification
lake env lean ResearchVerification/Erdos1052/CircularPacketArithmetic.lean
```

The permitted axioms are propext, Classical.choice, Quot.sound. Verify the actual pushed commit and audit results. The five arithmetic helpers are not a formalization of the forest theorem. The official target remains open. No official submission file exists yet.
