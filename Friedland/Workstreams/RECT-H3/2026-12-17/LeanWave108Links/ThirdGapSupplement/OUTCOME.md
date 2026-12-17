# Same theorem, additional negative-budget intervals

This incremental pass does not edit the frozen 106-run catalog, replay
its masks, or redo old geometry. `ThirdSupplement108.lean` adds a
separate list of 28 interval rows. The exact proportional rounding
reserve, parity owner counts, signed demand, and generic affine
endpoint logic are all reused. Only the 56 endpoints and the static
row tests are required. `supplement_grid` proves the literal grid
conclusion at `expected a b (a+b+1)` for all widths in those intervals.
There are no imported donor masks or packet assignments. The scope is
bounded and is not all of the negative-budget branch.

`ThirdSupplementDisjoint108.lean` checks at the interval level that
at least one of axis inequality, parity inequality, or either ordering
of the intervals separates every original/supplement pair. Thus its
nonoverlap result concerns all integer widths, not a sample. The
28 new rows have total length 95; their same-axis/same-parity intervals
are also disjoint by the adjacent-row checks in the generation audit.
The `extendsCatalog` union has an actual GridSpan proof independent of
reverse assembly.

The historical paper range has 607 packet positives and 8 joint
points after excluding the original catalog, canonical, direct-four,
and divisible gates. Four of the joint points are already excluded
from the actual `ThirdNegative107` callback. `ThirdGapRoute107`,
`ThirdDisjoint107`, and `ThirdGate107` handle the independent
geometry and branch separation. This update does **not** rerun the
paper's joint matrices, recover all packet allocations, or prove the
thin nonnegative branch. Do not subtract the 95 from a count that
already excluded those same widths.

## 607 packet branch: avoid redoing the charged fixture

`EarlyChargedThirdFixture102.third_gap_charged_fixture102` at the
pinned 53cb39ad tree already proves the only charged packet format
(14,43,58) by calling `SplitBatch27.Batch.key` on the existing
`Early29A14N0Proof`. Because that point is in the archived Wing scope,
the revised reverse route can use the archived witness rather than
port the charged transport. The other uncharged records use sizes
`j+1 ≤ size ≤ 2j+1` and need an actual simultaneous-label proof, not
just the inequalities in the paper's certificate checker.

The retired strict shape for many pure certificates is
`PhysicalPacketPlan96`, with a bijection between the occupied
evaluations and *all* sender labels, plus a forced cyclic placement
of receiver addresses. The paper's explicit allocations can instead
leave some donor labels unused, and the least-loaded-slot placement is
not in general the forced cyclic placement. Therefore a literal port
must accept a donor embedding into the full physical roster and a
certified arbitrary slot injection per packet. It cannot call the
current pure checker on the paper table simply by substituting its
original counts.

A reusable path is to generalize the already checked
`prefix_start_fit106/prefix_start_disjoint106` and interval-address
part of `physicalPlanOfTable105` from bijection onto the donor
roster to injection; then use the actual data `sz, source, target,
slots` and check local load, exterior membership and derivative
delivery. The filler term remains an independent cardinality argument
on the complement of the used exterior labels. The existing
`actualExteriorEvaluations98` and `grid_of_pure_cyclic_ambient98`
already expose the relevant injection and exact-grid interfaces.
This is a proof-path audit, not a newly verified all-packet theorem.

## Replay and measurements

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
With the verified Wave107 objects from `IMPORTS.tsv` and their pinned
dependencies on `LEAN_PATH`, run from this directory:

```bash
set -eu
mkdir -p obj
export LEAN_PATH="$PWD/obj:$LEAN_PATH"
for m in ThirdSupplement108 ThirdSupplementDisjoint108 ThirdSupplementReuse108; do
  lean -j1 -M3350 -DwarningAsError=true --root=src -o "obj/$m.olean" "src/$m.lean"
  leanchecker -v "$m"
done
```

`ThirdSupplementReuse108` gives `third_gap_after_compact108`, using
the revised Hit predicate in the *negative* callback, and
`after_compact_third108`, preserving the Middle/Archive assumptions in
the reverse route. It does not assert those assumptions without their
existing witnesses, nor assert that each extra row is a necessary
unsolved leaf. All three new modules passed both checks and only
standard axioms; review the log and timing pairs for per-module data.
The input JSON (SHA-256
`915dee5ebbab1a90805e3da207106a87a0e780119730ba94878f74bebcb29e81`)
is a record of discovery, not a logical dependency.
