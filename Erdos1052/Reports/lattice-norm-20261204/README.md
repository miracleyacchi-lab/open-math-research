# Lattice norm and modular multiplier compression — 2026-12-04

Original H2 remains open. [Lattice proof](PROOF.md), [modular proof](MODULAR.md), [arithmetic Lean candidate](../../../ResearchVerification/Erdos1052/LatticeNormArithmetic.lean). Public PROOF.md is condensed, not claimed byte-identical to the local full manuscript (local blob 4690fce0f8a1298ece034c352678e75fe5e4d3e7). MODULAR.md, three Python scripts, three JSON results, two logs, and the Lean source match their original local blobs. SHA256SUMS covers those ten exact files using remote paths. Full local archive includes the uncondensed proof and pending ledger notes.

Run from this report directory in Python3 with SymPy:
```bash
sha256sum -c SHA256SUMS
python verify.py > /tmp/lattice-verify.json
cmp verification.json /tmp/lattice-verify.json
python independent.py > /tmp/lattice-independent.json
cmp independent.json /tmp/lattice-independent.json
python modular_audit.py > /tmp/lattice-modular.json
cmp modular.json /tmp/lattice-modular.json
```

First complete verify.py run succeeded, second timed out. Independent symbolic and endpoint checks succeeded. Both modular executions matched byte-for-byte. No claim of two successful full verify.py runs. Finite controls do not establish the universal forest theorems.

At pinned repository root (Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53):
```bash
lake build --wfail
lake env leanchecker ResearchVerification
lake env lean ResearchVerification/Erdos1052/LatticeNormArithmetic.lean
```
Five extracted arithmetic declarations; allowed axioms propext, Classical.choice, Quot.sound. No local Lean/Lake (127). Check the specific Actions result before assigning kernel acceptance. No official checker or H2 submission.
