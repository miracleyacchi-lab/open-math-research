Adds every strictly admissible 4×9×c (14 triples, c=10..23).
Depends on previous b≤8 and (5,9) stable5 package (including
QuotientCase413), TernaryTangent and short-/nodal coverage.
Run python3 materialize_stage.py; sha256sum -c SHA256SUMS
then build modules.txt with Lean -j1 -M3072 -DwarningAsError=true.
