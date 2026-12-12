# Square H2 — exact list-based shape coverage pilot
Base e02a4d22795b8a9d25d0f427319f76bb987dfefa. Uploaded PC log 2026-12-12 14:49:28Z shows 10_76Shape3 (23aac87d...) deferred at RSS 24.18 GiB after array chunking. 10_77Shape2 and Shape3 failed recursion in shapeData (shared issue #2 exact old blobs f8cb82... and 73a358...). Preserve all passed source files. Use existing pinned chunk generator on the two old 10_77 declarations. For these three targets only, remove the redundant reverse-index arrays and the hundreds of individual fin_cases proof branches. A new generic theorem proves actual active coordinate coverage from equality with the filtered bijective row enumeration, giving both injectivity and surjectivity. Original normalized theorem, long factor rows, coordinate data, selected columns and rank source unchanged. Independent exact arithmetic checks that all 2080 retained coordinate codes have exactly the canonical cell/slice order. The remaining concrete equality is checked by Lean decide +kernel, no native oracle. One new shared module (not imported by already checked shapes), not yet built or memory-tested. 12_145 rank remains an independent open resource bottleneck, not fixed here. No PC settings or official submission changes.
[
  {
    "path": "ResearchVerification/Friedland/SquareH2/EvenSeeded10_76Shape3.lean",
    "source_blob": "23aac87d67a4a84a3b06ef4b3b968586bb9aadd9",
    "coordinates": 698,
    "own": 72,
    "originalChars": 188644,
    "updatedChars": 169573,
    "canonicalOrder": true
  },
  {
    "path": "ResearchVerification/Friedland/SquareH2/EvenSeeded10_77Shape2.lean",
    "source_blob": "f8cb82cb7be721c07f74e5b5874f7fbda5fbd5eb",
    "coordinates": 676,
    "own": 73,
    "originalChars": 189420,
    "updatedChars": 173311,
    "canonicalOrder": true
  },
  {
    "path": "ResearchVerification/Friedland/SquareH2/EvenSeeded10_77Shape3.lean",
    "source_blob": "73a3580f6d4eebf0dab8d7b4ed7bdf4f8dc1003b",
    "coordinates": 706,
    "own": 73,
    "originalChars": 189942,
    "updatedChars": 173831,
    "canonicalOrder": true
  }
]
