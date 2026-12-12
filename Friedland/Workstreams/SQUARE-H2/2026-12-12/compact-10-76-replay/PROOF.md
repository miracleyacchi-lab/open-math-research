# Square H2 — targeted compact 10x76 replay
Date 2026-12-12 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2. Start main 2d89c78e57d938e1c61ddba6a4bea02c2dad11b0; rebased non-destructively to 8f41f5c7d05df25c5c778162ec93396a9ca79ef0. PC report 2026-12-12T13:46:52Z, pinned 73e33c65a9f3cb1980bb52d98f4dfe67ba45ee9f: 885 kernel_checked, 15 resource_deferred, 15 blocked, 1727 pending, 1 running (10_16Part2FastChecks). All ten 10_76 rank and shape modules are resource-deferred; no direct proof error reported. Earlier 13:36:28Z report pinned a956e1f8826456fcad4d3193fe54fb03dcd8903d supplied 10_76Rank0..4 EXIT -10001 at 24.32/24.20/24.32/24.27/24.22 GiB, respectively; 61.10/112.15/101.21/72.53/68.14 seconds. Source blob Rank0 cac9627b373ce6d31bd756dba2ed7f8c5f44c7d1 and fingerprint f71e432786c0a73fa8c895960137ecbdff891f9399f18e47e5c754665202a586. Other four rank source blobs fc9232fbdc6e581b9128eb5dcaf0bf6f4ef65c1d, 5d589081aaead91eca1c22c3904c2c344c8bba26, d3fc3b3f4c99875db35be01710053da993f4aa42, 91b840af09eeca0aaaf8b0ee09fdba61f91ff578. Comparisons show no 10_76 or fixed dependency changes before repair; complete independent fingerprint recomputation not performed. PC evidence is not trusted CI or official acceptance.

Concurrent commit 73e33c65a9f3cb1980bb52d98f4dfe67ba45ee9f already changed five 10_16 FastChecks. Do not overwrite it; independent proposed extracted-row patch abandoned. Current task only 10_76. Preserve exact retained plan input 485b8e76129db99c84eae8c2964fc3f76577ea5b, original common layout, original coefficients, selected columns and swaps. Reuse checked-style compact pipeline from normalized smaller widths rather than monolithic seeded decide: compact per-point factor rows, exact normalization, inverse coordinate coverage, actual minor_eq and packed_unit1009 soundness, final EvenReducedUnits.bounded_of_units. Only square_76 statement is used by EvenAnchorIntegration; it remains exactly BoundedSquare 10 76. Old intermediate checked0..4 Boolean obligations replaced by actual IsUnit proofs, not assumed. No dense matrices, inverses or generated build products stored. One compact layout module added; root import added atomically; existing ten deferred modules and endpoint replaced.

Executed existing converter functions from pinned generator 476a5a0b00916f801aef0b99587df65555ae8d17, literal renderer 361eac6d1e5e7e43562d3cf10685ec0a6ff608a2, normalized converter 78a93d4ce75187c096a662407e3ea32ee1267f1d; existing literal regression passed. Exact modular elimination at p=1009:
[
  {
    "b": 0,
    "dimension": 608,
    "nonzeroPivotProduct": 776,
    "normalization": true,
    "coverage": true,
    "original_selected_columns": true,
    "original_swaps": true
  },
  {
    "b": 1,
    "dimension": 638,
    "nonzeroPivotProduct": 941,
    "normalization": true,
    "coverage": true,
    "original_selected_columns": true,
    "original_swaps": true
  },
  {
    "b": 2,
    "dimension": 668,
    "nonzeroPivotProduct": 554,
    "normalization": true,
    "coverage": true,
    "original_selected_columns": true,
    "original_swaps": true
  },
  {
    "b": 3,
    "dimension": 698,
    "nonzeroPivotProduct": 113,
    "normalization": true,
    "coverage": true,
    "original_selected_columns": true,
    "original_swaps": true
  },
  {
    "b": 4,
    "dimension": 576,
    "nonzeroPivotProduct": 185,
    "normalization": true,
    "coverage": true,
    "original_selected_columns": true,
    "original_swaps": true
  }
]
Pivot products nonzero (not signed determinants). Additional independent packed digit decoding matched 274360 original entries in 3610 rows, high digits zero; 3188 reverse entries matched. This is external integer evidence only, not Lean proof. Candidate full strict build/kernel/axiom audit and memory measurements outstanding; large coverage proofs may still need further compression. No new CI launched; next desktop target 10_76 compact layout, shapes and rank modules after existing FastChecks run. 10_77 deferred modules untouched.

Official definition at start blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc; PR #227367 open/unmerged, mergeable=false. CI 48957142566 completed 10_17Rank0 and 12_14Rank0 successfully, 20_34Rank0 cancelled, FastChecks/PackedCheck0 failed previously with runner shutdown evidence. CompleteSquareH2.h2, official checker and exact submission not completed. No Issue #2, PR, task, PC or CI setting changes.

Storage: original guard blob f804502402a6d60538e655d44072a3077f239f81 run locally on exact changed path/size surrogates (root and note conservative upper bounds), passed 14 distinct blobs / 1174443 bytes. Actual generated content checked independently in connector against those bounds; no whole-repo local preflight (Git DNS unavailable). No local Lean. Source generation executed in isolated JS with original pure converter functions, not entire Node CLI. Readback exact required. Commit containing this note identifies the repair SHA.
