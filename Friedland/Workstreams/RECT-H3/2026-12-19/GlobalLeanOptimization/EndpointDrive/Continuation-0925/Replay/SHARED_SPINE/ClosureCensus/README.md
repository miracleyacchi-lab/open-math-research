# Active-overlay-aware Case 3a import census

Run from the restored workspace root: `python3 /path/to/census.py` or
`python3 /path/to/root-edges.py`. No Lean executions are performed.
Old official baseline `5a1c4ba0136f3452066487e05fc32681e793185e`;
comparison includes new A17 second group `OfficialAfterThirdWingA17Second0925`,
source SHA-256 `89a81a87c567a4cb5cfa7c3924003af4769726bc0b1eb2f037b500d424defb5b`.
Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, Lean 4.33.1.

For local legacy names, the scanner first looks for a source alongside a
byte-matching archived .olean, then the selected artifact's companion src
directory, then other source candidates. Mathlib files use their package
source. Sizes total .olean, .olean.private, .olean.server, .ir, and .ir.sig
when present. The root-edge sizes are incremental relative to the preceding
official root plus the geometry/minimum FTA imports, not a claim that
deleting a module preserves the scope or that the given bytes are RSS.
This is a read-only source-header estimate, not a compiled dependency map,
not a proof about the standard instance symbol, and not strict/kernel evidence.

Supersedes historical source-based estimates that followed the old
`SixOneOddBudgetD1.lean` umbrella import. Its active .olean SHA
`09a7712efbf7c1cc7a49d35bfd492cfa7d36a7f146c0007aa1d76208bb3d886c`
matches the narrowed sealed source already using only Omega and FinCases.
