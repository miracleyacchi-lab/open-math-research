# Reproduction

Python 3 with SymPy required. From this report directory run `bash RUN.sh`. The regression is not a Lean proof.

Use the existing pinned repository `miracleyacchi-lab/open-math-research`, Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The module is an arithmetic-only research candidate. After placing it at `ResearchVerification/Erdos1052/EntropyPacketArithmetic.lean` and adding its import to the active root, run from the repository root:

```bash
lake build --wfail
lake env leanchecker ResearchVerification
lake env lean ResearchVerification/Erdos1052/EntropyPacketArithmetic.lean
```

Verify the exact commit's workflow and namespace axiom audit (allowlist propext, Classical.choice, Quot.sound). No upgrade, force push, or official submission is implied. Original H2 remains open. Local Lean was unavailable; see environment.log.
