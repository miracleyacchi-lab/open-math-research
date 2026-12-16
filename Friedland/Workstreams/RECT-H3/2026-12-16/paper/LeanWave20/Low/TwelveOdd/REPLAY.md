# Short band: a=12, b odd, c=b+9: two-plane construction

- Base: 061c3483ce3c8a62fb0d5ce2713580d251ffb826. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Direct input source hashes in INPUT_SHA256.
- Literal theorem RectangularH3.QuotientBinary.seed_12_13_22: GridSpan 12 13 22 77. This uses the simultaneous Wave 20 PencilWideBudget.grid_divisible theorem (actual namespace RectangularH3.ShortPencil.Wide), since c = 2 * 11 and R = 11 * 7. No binary certificate, experimental result, or computed rank is needed. Include the checked Wave 20 pencil dependencies on LEAN_PATH.
- General theorem RectangularH3.SubmissionWave18.ShortBands.band_12_13_22: every odd b >= 12 has GridSpan 12 b (b+9) (expected 12 b (b+9)). This uses short12_filtered and a kernel-checked residual-list test, not a numerical extrapolation.
- residual_12_13_22_iff removes exactly (13,9) from the corresponding sufficient finite list. It does not prove the rest of that list, all firstAxes, or the official H3 theorem.
- Check SHA256SUMS and the direct source hashes (in a flattened prior checked source directory). With earlier compiled dependencies and the current directory on LEAN_PATH, in the listed order:

      while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

The .ok receipts bind sources and logs. Empty .log means silent success. The last two logs print the terminal axiom dependencies. These are successful Lean elaborations with kernel checking, not independent checker or official acceptance.
