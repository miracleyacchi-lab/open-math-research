# Memory-bounded replay

Use the Lean 4.33.1 / Mathlib release pin from Wave 10. Add the already
verified earlier modules to LEAN_PATH; use one module per process
with `lake env lean -M3072 -j1 -DwarningAsError=true -o Module.olean Module.lean`.

Near order: OddFirst, OddCycle, OddOwners, OddLabels, OddGate, OddDelivery.
FirstGapQuarter can be built after OddGate. Short: LastShortSeed, then
NextShortSeed and CubicShortSeed. Wave11Reduce imports only the already
checked dispatcher; its new certificates are ordinary theorem inputs.
Packet overflow and contact modules have explicit import headers and
individual axiom audit logs. Do not import archival drafts.
