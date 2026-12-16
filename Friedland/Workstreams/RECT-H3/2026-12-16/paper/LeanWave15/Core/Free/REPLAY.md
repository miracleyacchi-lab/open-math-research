# Free Gale relations supplement

Build AxisFreeRelation then AxisFreeBlocks after GaleBlocks and
GaleRestrict under the same Lean 4.33.1 command as AxisGraphCoverage:
lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean.
The .log files contain the Lean axiom reports. Dependency hashing is the
same as for the graph packet.

M: AxisGraph.span_of_relation realizes arbitrary h-row relations on R
actual pair normals whenever c+h ≤ R and their Gale test is injective.
We choose c independent vectors of the actual kernel. No identity minor
and no exact rank or surjectivity hypothesis on the relation matrix is
needed. AxisGraph.assemble permits heterogeneous local capacities and
arbitrary choices of local relation matrices, simultaneously realizes
these using a single pair list and delivers genuine ComplexSpan.
O: the specific local block tests outside known gates still need witnesses.
No unconditional proof of all H3 or independent kernel acceptance claimed.
