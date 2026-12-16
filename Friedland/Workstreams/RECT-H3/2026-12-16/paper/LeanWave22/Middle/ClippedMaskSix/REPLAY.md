# Actual clipped arbitrary masks: 6 new cases

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Uses the previously verified arbitrary-mask row method and the current
verified Wave22 middle roster. Exact direct import sources are pinned
in INPUT_SHA256.

Per receiver there are two masks with independent injective slot maps.
The available middle width is k. Every reserved evaluation retains
at least one actual selected product; the two overlaps are shortened
only to the available width after reserving that unit. The map to the
two packet channels is injective on the evaluations of each shared slot.
A collision cannot identify source products because row selections from
different packets use disjoint supports, and selections within one
packet use the checked injective middle-label map. `receive` restricts
the original actual row embeddings by the verified credit bound.
No truncated abstract independent derivatives replace physical rows.
`permuted` then constructs all receivers in one Layout and uses
`grid_of_placements` on that single genuine tangent family.

Both balanced cyclic inputs (`grid_rot`) and arbitrary full and partial
permutations and arbitrary exact owner mass (`grid` in MidAllMaskClipFree)
are covered when their Boolean tests hold. The arithmetic check reserves
all evaluation labels of each used packet and pays the needed ordinary
exterior fillers. No unsupported tail-combination assertion is imported.

All 6 listed keys have actual unconditional GridSpan; the prior explicit
middle remainder is reduced from 156 to 150 by `remaining_iff_clip22`,
a refinement of the original Wave18 200-key equivalence. Named lower
coverage, relative to the older arithmetic census, is
26,280/26,430. The underlying census is not part of the Lean theorem.
These results are not a proof of the remaining keys or of all H3.

Verify `sha256sum -c SHA256SUMS`, then compile in ORDER one module at
a time with previous dependencies on the LEAN_PATH:

    while read -r m; do
      lake env lean -j1 -M3500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
    done < ORDER

The optional C++ proposer uses only arithmetic and is not a dependency
of the proof. The Python emitter compares against the literal plan data;
the Lean Boolean checks and the geometry implication are what establish
the exact cases. The compile logs show the kernel and axiom checks. No
official checker result.
