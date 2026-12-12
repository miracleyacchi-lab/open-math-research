# Square H2 — blocked odd-input permutation replay (2026-12-13 JST)

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2. Start main fb7a4933e0bfa371d0d0309b1d50c4012615157d; desktop report UTC 2026-12-12T21:38:09Z, published 21:38:14Z, pin e2ac448405ba0e3d75290b87e980aafac3f3adb0, lock held at report, endpoint not_verified. Counts: 1098 kernel_checked, 18 resource_deferred, 39 blocked, 1 running, 1512 pending; no build_failed/kernel_failed listed. Running EvenSeeded12_33Rank4 left untouched. Compare pin to start: two commits, only Erdos records and previous HeadCore audit docs/scripts, no Lean or toolchain changes. Both source blobs match report; source fingerprints recorded but not independently recalculated. RSS 24.31 GiB (OddLiteral11_11Input) and 24.27 GiB (OddHead11_16Input), EXIT -10001, build, 55.12/60.07 s. No exact declaration-level profiler; permutation replay is a candidate bottleneck.

Replace flat permutation arrays by shared 64-entry chunks, balanced concatenation for the original public arrays, balanced range lookup for forward/backward (same modulo, same valid-index values). Every valid index routes to its original value. For each inverse identity, prove local Fin ranges of at most 32 entries via kernel decision and combine with a balanced Nat bound case split and Fin.ext/omega. No factor, selected equation, matrix, theorem statement, import or proof endpoint changed; no new active module. Exhaustively checked both permutation compositions and generated array lookup against original arrays, all other literal arrays and post-permutation suffix unchanged. The finite inverse proofs are real Lean proof obligations, not imported external booleans.

[
  {
    "file": "OddLiteral11_11Input.lean",
    "oldBlob": "a487aedc8ec47e9b55e679177fa3d5564b555269",
    "fingerprint": "783136e6144439c6b975509a4f0e7c62b950c1332362c98fc83e290dd1507140",
    "n": 1331,
    "checked": 2662,
    "blocksPerDirection": 42,
    "arrayChunksPerDirection": 21,
    "oldBytes": 24612,
    "newChars": 75784,
    "otherArrays": 2
  },
  {
    "file": "OddHead11_16Input.lean",
    "oldBlob": "67962befa7f1c07a70885c1a22375af0ea3efc06",
    "fingerprint": "deab73f311a0c9eaa7960b75f63312a28222816ff447cfec3616d0648b7f0939",
    "n": 2816,
    "checked": 5632,
    "blocksPerDirection": 88,
    "arrayChunksPerDirection": 44,
    "oldBytes": 55043,
    "newChars": 166195,
    "otherArrays": 5
  }
]

Candidate only: local Lean and direct Git DNS unavailable; strict compilation, kernel replay, actual peak RSS, full preflight, official checker and official submission not run. Actual changed UTF-8 data checked against original guard limits in connector; Python guard itself not run. Next PC targets these two modules and dependents, not current active Rank4. Latest official PR #227367 open/unmerged/nonmergeable at start, official H2 definition blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc. CI 49011912062 success for earlier Shape2; no reuse as evidence for these changes. Stage 1 remains. Other 16 resource-deferred modules still need diagnosis; no broad rewrites.
