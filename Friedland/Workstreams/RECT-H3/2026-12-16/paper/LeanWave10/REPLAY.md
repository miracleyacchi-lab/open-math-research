# Memory-bounded replay

Use Lean 4.33.1 and the Wave 9 Mathlib pin. Put the appropriate verified
earlier modules on LEAN_PATH. Use one process per module
(`lake env lean -M3072 -j1 -DwarningAsError=true -o Module.olean Module.lean`).
No optional contact/near/GF5 frontier is imported by the dispatcher.

Core order: `Short/HardCriticalG59`, `Short/CriticalLiftG59`,
`Wave10Routes`, `Wave10Short`, `SubmissionWave10`.
`Short/SmallSeedArithmetic` is a separate width-five/six seed catalogue.
Near order: Rounding, Bits, Demand, Counts, Plan, Concrete.
CyclicBudget, GraphBudget and LongJumpLimit are independently checked.
The graphs and spectra named in individual files specify their imports.
The right-inverse solver and packed product soundness in GF5 have
separate imports; do not treat the solver by itself as a fixed case.
