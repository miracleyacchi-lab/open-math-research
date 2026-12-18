# Replay

Use the same Lean/Mathlib revision and predecessor dependencies pinned in
the [preceding packet](../PaperProofFromH3-Row4PairedGeneral/README.md).
The `Proof/` source imports list dependencies; keep the names unchanged.
For each module, run strict Lean before independent kernel replay.
No comparison of printed certificates is used in place of the kernel.

`Replay/` contains captured logs, numerical source data and the
generator sources used for this packet. The **third** and **middle**
batch inputs audit a pinned receipt of SHA256
`28eff2d8a381e4a993a6ba113bfe2dd3d12e1d1cfbed30defff0d09971ad54fd`
found in the predecessor; choose ordinary receiver indices 0–15.
The Python generators do not grant trust to output: the relevant
finite equality and label lookups are rechecked by Lean.

Two-ticket rank verification uses the integer residues in
`ExactSeat36Modular.json`, a generated candidate right inverse and
a kernel proof of all 841 products, over `ZMod 65521`.
