# Intrinsic full-relation exit

This continuation of the cd69133e1512a4adbafcfac56635ecac9f7b588c archive
uses GenericExit27 and RelationKernel28, with the transitive dependencies
in INPUT_SHA256. A finite, point-dependent profile now needs no matrix of
preselected coefficients, no transport between frames, and no prior
full-spark or incidence hypothesis. Intrinsic equal ranks of the restrictions
of the complete relation space suffice. The construction first produces
the coefficients and actual incidence and then applies the finite-family
exit, all over the same ambient marks.

Remaining input is spelled out in IntrinsicProfile28 and no_intrinsic28:
the selected and containing spaces and dimension constraints, independent
lifts modulo the selected space, outside motion, quotient tangent costs,
equal ranks for the restriction maps of the relation space, and the
actual numerical tests. These are not asserted for every failure of H3.

To replay: Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
the direct imports and their dependencies on LEAN_PATH, then
```sh
sha256sum -c SHA256SUMS
lean -M3600 -j1 -DwarningAsError=true --root=. -o RelationExit28.olean RelationExit28.lean
```
