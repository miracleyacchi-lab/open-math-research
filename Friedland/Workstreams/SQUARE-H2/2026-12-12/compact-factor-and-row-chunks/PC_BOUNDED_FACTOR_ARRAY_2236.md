# Square H2: bounded factor-array replay for memory-deferred 10x16

2026-12-12 JST. Base 2d89c78e57d938e1c61ddba6a4bea02c2dad11b0. PC issue #2 report 2026-12-12T13:36:28Z: 885 kernel-checked; 10 resource deferred; 93 blocked; endpoint not verified. Five Part0..4FastChecks are resource-deferred, not disproved.

This patch leaves the original factor rows, selected coordinates, columns, packed inverse certificates, public fastA_eq/fastCode_of_chunks/fastCode_list, and final theorem unchanged. Each 128-entry factor segment is checked once as a local flattened array, with its eight packed row lookups linked symbolically to the unchanged global factor. Grouped quotient/remainder transport (previously only Part0) replaces the 64-case flat proof in Parts1..4. No new split modules, no new axioms, no native_decide. Independent BigInt decoding checked all 10240 retained original coefficients against the actual literal arrays, including zero high digits. Only the five already-deferred FastChecks sources are changed. All prior verified square sources and the active PC checkout are untouched by this commit.

Targeted GitHub offload defaults now select just these five changed modules; FastChecks also qualifies for the existing bounded swap option. Existing failed hosted jobs ended with runner shutdown / EXIT 143, not a mathematical contradiction. This candidate is not compiled or memory-benchmarked yet, and hosted RAM is lower than desktop RAM. Do not mark as verified until strict build, leanchecker, and axiom audit all succeed. No official submission. The 10x76 seeded monolithic rank modules are separate remaining targets.

Per-module inventory:
[
  {
    "part": 0,
    "oldlen": 33215,
    "newlen": 48964,
    "source_blob": "6e888d5d613d0c5423478116183dc03b18dc2ce2",
    "original_coefficients": 2048,
    "local_array_checks": 16,
    "local_row_checks": 128,
    "grouped_outer_cases": 16
  },
  {
    "part": 1,
    "oldlen": 70025,
    "newlen": 48916,
    "source_blob": "45b204007e13368a0ea1b6b8b90f2ed68403da60",
    "original_coefficients": 2048,
    "local_array_checks": 16,
    "local_row_checks": 128,
    "grouped_outer_cases": 16
  },
  {
    "part": 2,
    "oldlen": 70032,
    "newlen": 48930,
    "source_blob": "596c4119fc512088c505f6a4f8040c6b74ea30b5",
    "original_coefficients": 2048,
    "local_array_checks": 16,
    "local_row_checks": 128,
    "grouped_outer_cases": 16
  },
  {
    "part": 3,
    "oldlen": 70029,
    "newlen": 48924,
    "source_blob": "8b337b4d1bf332b51832956ed527cfa776bafea2",
    "original_coefficients": 2048,
    "local_array_checks": 16,
    "local_row_checks": 128,
    "grouped_outer_cases": 16
  },
  {
    "part": 4,
    "oldlen": 70031,
    "newlen": 48928,
    "source_blob": "1007a042b5fc7baa0318bc5dd4d86c1935e9e978",
    "original_coefficients": 2048,
    "local_array_checks": 16,
    "local_row_checks": 128,
    "grouped_outer_cases": 16
  }
]
