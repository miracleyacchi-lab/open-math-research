# Short-axis grid certificates: Lean 4.33.1

Use the pinned mathlib environment and previous checked short-axis, binary and
integration dependencies through Wave14. Resolve previous modules by the source
digests in DEPENDENCIES.json (each closure digest combines a module source digest
and the ordered direct dependency closure digests; library modules use the
pinned toolchain). In a clean directory containing this delta, set LEAN_PATH to
the already checked prerequisite olean directories in the same environment.
Run:

```sh
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH"
while read -r m; do
  cap=3400; case "$m" in Wave15Eight*) cap=3850;; esac
  lean -DwarningAsError=true -j1 -M"$cap" --root="$PWD" -o "$m.olean" "$m.lean" || exit 1
done < ORDER
```

This lists only new reachable modules. Larger certificates need a sufficient
memory margin; use one Lean process at a time. Logs record the actual machine
run, occasionally two elaborator threads. The previous 8x15x16 Base was reused
unchanged. Raw witness JSONs are the inputs, not a proof: the packed trees are
checked by Lean against all quotient rows. The compact literal elaborator only
encodes untrusted natural-number data. The kernel checks all four families of
row equalities, the old-pair identity, and their conclusion through fastest_grid.
For seeds using InlineReduced15 the cache materialization is eliminated and
the last two checks are replaced by the proved packed-digit projection and
a one-time bound on all inverse columns. No external rank calculator, override,
extra axiom, or assertion of all-parameter H3 acceptance is used.

Checked new critical GridSpan seeds: 8_15_16, 8_23_26.

The shell wrapper changed after the compiler had emitted 8_23_26 Slice1. The wrapper exit line is retained in the raw log. The emitted olean was imported by the accepted FinalCached module; its declarations are used by that proof.

## Infinite-width corollary, not a finite extrapolation

The accepted eight_region_four theorem applies to every strict (8,b,c)
with c≤b+6 and these restrictions:
- c−b=1: b≤31;
- c−b=2: b≤27;
- c−b=3: b≤23 or b odd;
- c−b=4,5,6: arbitrary b.

It uses the verified plateau reduction: only same-gap, same-parity seeds
whose widths are not larger than b can be invoked. In particular the new
(8,23,26) certificate gives all larger odd widths at gap three by actual
two-step tangent extensions, not by inferring from a finite sample.
