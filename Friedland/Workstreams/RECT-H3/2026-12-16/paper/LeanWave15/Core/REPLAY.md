# Coloured graph normal packing (Wave 15)

**M / Lean.** Use Lean 4.33.1 with the same mathlib and archived
source modules as the preceding waves. Keep all checked modules unchanged.
Compile the following files in order with their module directory on LEAN_PATH;
for each module N the command under the corresponding Lake environment is

    lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean

1. AxisGraphControl (CauchyPlus, ContactColumns)
2. AxisGraphPairs (also NodalGeneric)
3. AxisGraphDirect
4. AxisGraphCapacity
5. AxisGraphCoverage (also DirectPacking, DirectAxes)
6. AxisGraphRemainder

The adjacent logs include the axiom reports of the named results. Strict
result: for 4≤a≤b<c<(a−1)(b−1), R=ceil(abc/(L+c)), L=a+b−2, E=ab−R=L+d,
d≥3, two equivalent sufficient tests for the same packing are
* there is q≥2 with dq≤L and c≤(R−c)q;
* 2d≤L and (R−c)(L mod d)≤RL−Ec.

The exact integer-grid result is AxisGraph.strict_grid or
AxisGraph.strict_remainder, respectively; the second criterion loses no
cases to an arbitrary choice of q. In particular every 3≤d<L dividing L
works (strict_dvd). The intermediate critical complex witness is strict_span.
These are universal implications with all geometric hypotheses discharged;
failure of their numerical test is not evidence of an H3 defect.

The star-of-differences construction is inspired by the 2026-12-15
FREE_COORDINATE.md of all-normal-layers-through-seven-and-superquadratic-width,
but replaces eigenvector choices with explicit rank-one pairs. No assertion
from that paper is an axiom here. Context: integrated manuscript 406860f29b06ae98dba887dbedf753496ea0803d;
foundation branch a6a4d5f032a310daa3420020a22accb4b4d7dc91;
archive main reviewed at 568b19d339574a125a0bac7fab0c48107a0b112f.
The Lean namespace is RectangularH3, not the separate foundation namespace.

DEPENDENCIES.json contains the archived research-source import closure. For
each module, tree_sha256 hashes the UTF-8 source SHA256 hex and the
research-source child tree hashes in import order, each followed by a newline.
Run sha256sum -c SHA256SUMS here for the new packet.

**O.** This is not a proof outside this gate of all smallDeficit, early,
or the final H3 theorem. Compiling these modules and checking their axioms
does not itself constitute a separate kernel replay or LTS acceptance.
