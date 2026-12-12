# Retained 12 x 33 x 33 normalized anchor: direct compact unit replay

Target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2. Start main 547cc77b17b803fb4925080ba44822be0c32e2a7. Desktop Issue #2 report_updated_utc 2026-12-12T23:38:29+00:00, pinned 917c6e72563e6b275eed63ed08bdabba93377ef6. Counts: 1099 kernel_checked, 115 resource_deferred, 40 blocked, 1 running, 1413 pending. Reported current EvenSeeded14_17Rank1; not touched. Six 12_33 Rank and six Shape modules were resource-deferred, build exit -10001, 63.28--75.10 s, RSS threshold 24.18 GiB. Direct source blob Rank0 03e3028fc7cd8b21254bdc02183d1fab0a84719a and Shape0 cb2e5ef461abbda3af333714580aaa3065289ad8 match report. Compare e2ac448405ba0e3d75290b87e980aafac3f3adb0 to starting main shows only unrelated RectH2 and two Odd input changes in active Lean. Environment pin paths unchanged in that comparison; no independent fingerprint recomputation.

Regenerate the exact retained normalized data from plan blob e7d161bd1d55b5dd96512dc454f0e49b227caa9d (a=12,m=33,r=172), using the audited pure functions in generate_square_h2_reduced.mjs 476a5a0b00916f801aef0b99587df65555ae8d17, render/eliminate in convert_square_h2_literal_active.mjs 361eac6d1e5e7e43562d3cf10685ec0a6ff608a2, following convert_square_h2_normalized_active.mjs. No new coefficient search, swaps or chosen columns. External exact GF1009 elimination and complete active-coordinate and own normalization checks succeeded for every block; all 68,112 long-factor digits decoded exactly from base-1009 row codes. Pivot products (without permutation sign):

```json
[
  {
    "block": 0,
    "own": 28,
    "dimension": 330,
    "pivot_product_mod_1009": 59
  },
  {
    "block": 1,
    "own": 29,
    "dimension": 306,
    "pivot_product_mod_1009": 628
  },
  {
    "block": 2,
    "own": 28,
    "dimension": 350,
    "pivot_product_mod_1009": 829
  },
  {
    "block": 3,
    "own": 29,
    "dimension": 326,
    "pivot_product_mod_1009": 314
  },
  {
    "block": 4,
    "own": 29,
    "dimension": 304,
    "pivot_product_mod_1009": 554
  },
  {
    "block": 5,
    "own": 29,
    "dimension": 282,
    "pivot_product_mod_1009": 54
  }
]
```

Use the existing EvenReducedUnits.bounded_of_units (blob 17dd0b9872d968f8aa74e7f9d2883da373df40e8): it takes any single common Layout and a ReducedData for each block, together with actual normalization, exhaustive covers and complex unit of the actual minor. Therefore use the explicit compactLayout directly, not an unnecessary equality to the generated layout. Original owners/groups/scales are regenerated identically and shared by every block. All three premises are expressed using the existing compact proof method, with ReducedCompactFactors, ReducedCoverInverse and PackedUnitReplayTactic1009. The final theorem square_33 : BoundedSquare 12 33 is unchanged; intermediate checked{i} (boolean) replaced by actual complex unit{i}. The expected rank and integer-grid bridge are unchanged. No new assumptions or trusted external computation. One added active module and exactly one matching root import.

Reproduction: run existing normalized converter for EvenSeeded12_33 to a new directory; remove layout_eq declaration from CompactLayout, replace (layout plan) with compactLayout in all other generated files, remove the corresponding rw [layout_eq] lines. No other generated content changed. Use original Input for generation only. No Lean executable here; these are uncompiled candidates, not verification successes. Next PC targets: CompactLayout then six Shapes, then six Ranks and square_33. No duplicate CI dispatch. Official H2 definition 9db47a73a371230a4a82175a6afa8d45ca6c8ddc (same statement); PR227367 open/unmerged, mergeable=false at start, exact h2 not verified. Starting main CI 49037319351 pending, 49037319281 failure (not attributed to this case). No official checker run. API exact storage/path and scoped import checks; local full storage/workstream guards and preflight unavailable.
