# CENTERED endpoint 146: verified reuse boundary

This is a dependency and resource audit, not a new Lean proof, a new result
on other parameter values, or a submission. The existing
`RectangularH3.Centered.Tight.centered_25_25_89` gives
`GridSpan 25 25 89 (expected 25 25 89)`, with exact rank 407 and the
original grid of 111,251 values per coordinate. The existing endpoint
proof and its kernel replay are untouched. No heavy official ancestor
or proof was built for this audit.

## What is replayable

The exact frozen source/log manifests of 142 and 146 read back cleanly.
The 146 manifest SHA-256 is
`27cf9fd8c76d8fedf7cf7f89bea64532318f795cd60d65cd785d20171574b2f0`.
The compiled dependency graph in the present cache resolves all **53**
research modules and **15** direct external objects; no missing module
or newer source/input was seen. The existing 146 sources, run receipts,
strict compiler options, and observed object hashes are enough to
identify the successful staged jobs. A clean build was not repeated;
that remains a separately checkable operation with pinned sources and
matching Lean 4.33.1/Mathlib caches. An old release can be read from its
archived manifest, not inferred from a live branch name.

The arithmetic checker `CenteredTightRaw141` is Lean-only. Five
independent group files import it and prove one Boolean proposition for
each concrete receiver (five declarations per file). They do **not**
solve one `∀ g : Fin 5` by computation. `CenteredTightErase143.check_eq`
connects those raw outputs to the actual typed slot-book receipts, and
`CenteredTally137.from_receipt` connects the one-pass tally to the
mathematical instructions. The previously verified geometry then
yields a shared tangent witness; numerical tests alone are not assumed
to establish full rank. The recorded final axiom report contains only
`propext`, `Classical.choice`, and `Quot.sound`.

## Exact cost and what it means

| Existing test | Wall seconds | Peak KiB | Result |
|---|---:|---:|---|
| Typed arithmetic, one receiver | 4.204 | 3,432,780 | Lean memory exception |
| One raw receiver | 3.645 | 2,093,148 | Compiled |
| One raw receiver replay | 4.504 | 1,896,208 | Passed |
| Raw `∀ Fin 5` attempt | 12.497 | 3,431,108 | Reduction failed; not a proof |
| Five groups, builds summed | 68.920 | 2,444,792 | All passed |
| Five groups, local replays summed | 74.621 | 1,896,556 | All passed |
| Seven 146 build stages summed | 76.280 | 3,064,876 | All passed |
| Seven 146 replay stages summed | 79.952 | 2,664,432 | All passed |

These are measured successful stage costs from the earlier run (failed
attempts listed separately), excluding lock waits, with maximum RSS of
any one process, not aggregate runner RSS. Groups ran serially with
`lean -j1` for compilation and the existing shared memory gate. A larger group or
different fixture may need smaller batches; no full-envelope time or
memory guarantee follows.

For the precise frozen roster, let (M_i=lfloor(i+1)407/25
floor-
lfloor i407/25
floor). Receiver (g) visits (407-M_g-M_{g-1}) labels,
and has (89-M_g-M_{g-1}) slots (indices modulo 25). Counting the
original membership tests in `CenteredFlatten133.SlotMap.visible` gives
**528,341** slot/label predicate checks. The one-pass histogram scans
**9,361** label effects and then inspects **1,411** output slots.
`CenteredTally137.slot_tally` proves correctness of the replacement.
56.44 is a source-level count ratio, **not an observed speedup**.
See operation_counts.json.

## Reuse policy

1. Retain the `CenteredTally137` import closure (42 modules,
   201,449 source bytes) for the next certificate. These modules do
   not import the present fixture. Compile only changed prerequisites and
   consumers in topological order; preserve existing objects and logs.
2. Generate independent receiver declarations with
   `emit_receipt_groups.py`. This exactly regenerated all five archived
   files byte-for-byte. For a new fixture, first try one representative
   and one worst-width receiver, then size the groups using measured
   peaks and build serially. Always check all receivers required by the
   new proof and retain the erasure equivalence. Repartitioning is
   structural only; changing data requires checking the new numbers.
3. The no-change cache exercise took 2.7693 s and marked 0 modules.
   A temporary group source edit marked exactly that group and the final
   theorem (2.8463 s). A temporary raw source edit marked the raw file,
   its five groups, erasure and final theorem (2.6517 s). No source in
   the release or existing object was changed, and these checks only use
   `lean --deps`, not elaboration. On an unchanged archive this avoids
   needlessly paying the previous 156.232 s of successful 146 stages.
4. State the limitation explicitly: all 25 data rows now live in the
   same raw module. Changing even one row invalidates all five group
   objects; proving a parameterized per-receiver decoder with disjoint
   fixture shards would be needed to reuse individual group objects
   across such a change. Do not treat that proposed optimization as
   proved. Geometry and tally still remain cached.

The batch/final official checker has not been operated. A single-file
flattening can erase the lightweight import isolation, so staged peaks
cannot be extrapolated to it.

## No-build replay of these observations

With the exact 146 source/log archive in RELEASE, matching raw source
RAW, the same resolved build cache on LEAN_PATH, and Lean on PATH:

    sha256sum -c SHA256SUMS
    (cd "$RELEASE" && sha256sum -c SHA256SUMS)
    python3 cache_exercise.py "$MATHLIB" "$RELEASE" --raw-source "$RAW"
    python3 emit_receipt_groups.py "$RAW" "$FRESH" > "$PLAN"

Compare generated group bytes to the archive and compare the signatures
and changed sets (not wall times) to receipt.json. Detailed version,
dependency, object, and source fingerprints are in centered146.dag.json.
The optional metadata exercise does not launch `lean -o` or rerun a
completed verification. On a future non-identical input it is an
invalidation check, not a certificate of correct reuse.
