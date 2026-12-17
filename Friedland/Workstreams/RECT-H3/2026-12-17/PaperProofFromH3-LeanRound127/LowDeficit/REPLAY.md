# LowDeficit127 bounded replay

This is the low-defect row \(E\le3b\), not the fixed-gap \(c=L+3\) row.
`LowDeficitInterval127.lean` proves the exact lower/upper floor formulas
and preservation of the critical label count. `LowDeficitProjection127.lean`
reuses the actual literal three-arm projection and grid interpolation; the
auxiliary bound \(c>3L\) makes the early \(c\ge L+5\) cutoff automatic here.
`LowDeficitLift127.lean` imports the actual verified terminal/penultimate
geometry. Its unconditional subtheorem is \(E\le L+1\). Its wrapper for all
of row 3 still takes actual endpoint witnesses above that band.

The separately checked `BoundaryPlateau.olean` from the row-2 packet is
reused, not rebuilt. The seven `Nodal*.lean` files are exact archived
sources copied without changes from the fixed tree e793db9994df1f3a5f4ac3e7e079fa24023b20b2 (see `SOURCES.tsv`), not seven new
mathematical results. They construct the actual witness, not an axiom or
paper rank claim. The finite SECOND/THIRD computations and wide
moving-contact geometry are **not** admitted as Lean facts here.

On the parent workspace with the frozen Lean/mathlib and earlier compiled
modules in place, use:

~~~sh
bash run.sh LowDeficitInterval127 LowDeficitProjection127
bash run.sh NodalContact NodalIndependent NodalGeneric NodalDual NodalWitness NodalAssembly NodalPlateau
bash run.sh LowDeficitLift127
~~~

The runner takes the shared lock before any Lean invocation, checks
MemAvailable >= 4450000 KiB, uses -j1/-M3350 for Lean, and bounds every
compile/checker execution at 210 seconds. Independent final module
replay traverses imported archived leaf proofs; no native-decide shortcut
or user-supplied axioms are used. Exact compile and checker receipts
are in each module's log, kernel.log and stats files as applicable.
