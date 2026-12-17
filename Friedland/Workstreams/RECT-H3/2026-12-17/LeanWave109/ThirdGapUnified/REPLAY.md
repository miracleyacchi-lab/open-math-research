# One signed and backwards third-gap route

`ThirdUnified109` joins the actual bounded integer `GridSpan` theorems of
the original 106 runs, 28 supplemental rows (95 widths), and the four
independently verified historical fixtures. The exact third dimension is
`c=a+b+1`; the actual critical rank and official grid bound are unchanged.
The previous analytic width test still applies first. The two remaining
signed callbacks are disjoint. Neither is silently treated as proved.

The backwards assembly now uses one coverage scope, preserving the
critical-rank endpoints in the original outer scope before pruning. The
two theorems `strict_after_unified109` and `literal_child_after_unified109`
connect to the literal archived upstream statements. These are reduction
equivalences: their explicit `Middle`, `Archive` and open-cell obligations
remain. They are not a full proof of the official theorem or a submission.

`ThirdUnifiedCount109` is an optional **audit-only** module. It proves in
Lean that the certified union has exactly 8,094 distinct dimension pairs
and that membership is equivalent to the route predicate. It reuses the
symbolic original catalog count (7,995 entries), its no-duplicates proof,
and the original/supplement disjointness proof. The only extra finite
enumeration verifies the 95 small supplemental keys' distinctness and
the four joint keys' disjointness, not any rank or donor mask. The proof
route does not import this audit.

`CENSUS.log` is separate C bookkeeping: of the 8,606 finite negative
pairs in the arithmetic predicate, 512 are outside this certified union.
129 are inside a separately archived Wing proof scope; 383 are outside
that scope, before other historical filters. All 512 are actual strict
critical-rank endpoints in this arithmetic audit. These are not counts
of unknown theorems, nor an enumeration of the unbounded thin
nonnegative branch. No symbolic proof that the full negative callback
contains exactly those 512 widths is asserted here.

## Replay

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
Use the previously compiled objects in `IMPORTS.tsv` and their matching
imports, with no changes to old source modules. Then from this directory:

    for m in ThirdUnified109 ThirdUnifiedCount109; do
      lean -j1 -M3350 -DwarningAsError=true -o "$m.olean" "$m.lean"
      leanchecker -v "$m"
    done

Both strict compilations and both separate Lean-kernel replays passed.
The separate replays use already built imported modules; they are not a
clean transitive rebuild or independent official checker acceptance.
The source and compiler logs show only the three standard axioms.

The optional arithmetic census takes the source paths of
`ThirdSegments107.lean` and `ThirdSupplement108.lean` and verifies their
SHA-256 values before reading the interval bounds:

    python3 census.py PATH_TO_ThirdSegments107.lean PATH_TO_ThirdSupplement108.lean
