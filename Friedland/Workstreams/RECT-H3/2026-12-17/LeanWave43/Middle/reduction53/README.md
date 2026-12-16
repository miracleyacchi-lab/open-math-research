# Narrow middle complement joined to the uniform sixth-excess theorem

`RectangularH3.Middle53.official` in Early53Reduction.lean is an exact
equivalence, not a pair of assumed input theorems:

    H3Exact ↔ ClosedInside ∧ ClosedOutside

1. Inside: 13 ≤ a ≤ 24 and a ≤ b ≤ 64. For each such pair it suffices
   and is necessary to produce GridSpan at the upper endpoint of each
   plateau selected by `Middle48.left Middle48.AtlasPair.atlas a b`.
   The proof combines all three previously formalized interior regions,
   the complete c ≤ L+4 band (PairWingLight39), the earlier geometric
   router, and the five individually checked chart batches.
   No c-wise hypothesis is imposed here. The .strip theorem is the
   corresponding exact statement for a single pair. The .covered theorem
   gives an actual GridSpan witness whenever the strict query's deficit
   is absent from that list.
2. Outside: for pairs not in that rectangle, keep only 5 ≤ a and
   deficit > L+6, always subject to Strict. The a = 4 and deficit ≤ L+6
   closures are discharged by .outside. This is intentionally a sufficient
   worklist, not a claim that no other known theorem applies.

The PaperInputs.smallDeficit hypothesis uses E ≤ 3b, so the uniform
E ≤ L+6 closure does not fill that whole field. In particular the proof
does not silently discharge smallWide (b ≥ 65), which lies outside.
Neither residual proposition is asserted here. No upper-equality case
is needed for the official strict theorem. The expected rank, Fin (2abc+1)
bounds, factor-before-target quantifier order, and velocities are the
original Target.GridSpan conventions.

## Arithmetic accounting, distinct from the Lean theorems

count.log reports only the previous wing47 list minus the five chart
batches. The five batches cover 2,644 of its 18,660 plateau keys,
or 8,518 of 95,365 strict triples. 16,016 plateau keys (86,847 triples)
are left *relative to these particular gates*. Further results may cover
some of them. No new triple count is added by the formal composition.
To repeat this bookkeeping from the original hash-bearing packets:

    python3 -B count.py report47/Early47Report.log pilot48/Early48BatchPilot.lean \
      batch48A13G00/Early48BatchA13G00.lean batch48A13G01/Early48BatchA13G01.lean \
      batch48A14G00/Early48BatchA14G00.lean batch48A14G01/Early48BatchA14G01.lean

## Verification

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
With the direct imports given in DIRECT_SOURCE_SHA256 and their own
dependencies on LEAN_PATH:

    sha256sum -c --quiet SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early53Reduction.olean Early53Reduction.lean

This packet records the terminal compiler and its four printed axiom
sets. Independent full-graph replay and the official checker remain open.
