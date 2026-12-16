# Modular strict H3 residual integrator

Build with Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, one module at a time and warnings as errors. Start from Wave17's exact interface, and build the Core/AllWidths, Low/FourManyGap, and Middle/SplitMore dependencies before Wave18Gates and Wave18Reduce. Build the earlier finite short-seed dependencies separately before Wave18Short; then Wave18Exact combines these two independent interfaces. Wave18OneShort also imports the new archive Seed8 wrapper. Wave18Filtered combines the one-eight-seed interface with the checked above-12 filter. Wave18Narrow uses the stronger short-seed margin reduction, removing next-tick and offset enumeration.

Expected result is an equivalence with the residual branches, not unconditional strict H3. Replay logs from leanchecker check the named local modules from imports; they are not an official Left to Solve submission/check.
