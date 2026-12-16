# Exact priced Gale and integer seeds

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Early49Seeds is accepted with warnings-as-errors, 36.06 sec and
2,269,936 KiB peak RSS, standard axioms only. No independent kernel
replay of this new module or its dependency closure is asserted.

**Block.ghosts** starts from a genuine simultaneous Gale Block and
turns its kernel into actual third coordinates, with some coordinates
zero. The zero third factors keep exactly the typed ghost constraints,
whose ownership is discharged by PairGhost39. **Block.piece** pays for
those same constraints. **near_one**, **near_two**, **near_pivot** and
**near_seam** are exact realized seeds. In particular, for all Q≥5:

    RectangularH3.AxisGraph.near_one :
      NatRealized 3 (Q-1) Q (Q+1) 0 0 (Q-5)

**two_bins** realizes a common assignment over both seat counts, rather
than applying the same slack independently at each receiver. The remaining
printed theorems give uniform one-mark and integer-density seeds. No
standalone numerical search, no finite format count, and no gap-free
coverage of H3 is claimed by these seed theorems alone.

Replay with the direct imports (listed by SHA256) and their dependencies
on LEAN_PATH:

    sha256sum -c --quiet SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early49Seeds.olean Early49Seeds.lean
