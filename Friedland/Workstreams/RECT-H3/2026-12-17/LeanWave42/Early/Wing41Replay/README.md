# Terminal replay: PairWingLight39

Companion to Wing41Delta (SHA256 of the source packet's SHA256SUMS: `b3e24ebb9000b60e00a8fb98831d3daf9b7e0da6852eef355b04c5e6ccaf1ee7`).

`leanchecker -v PairWingLight39` exited 0 using Lean 4.33.1 against already-built imports; this is a separate replay through Lean's kernel, not a second implementation. The replay log contains the single selected module. The JSON records the object hash before/after, the source hash and the waiting-plus-checking time. BINARY_SHA256 identifies the original checked object, not a required byte identity for another build. The source SHA is identical to Wing41Delta/Sources/PairWingLight39.lean.

To repeat, first restore the 273 sources and follow the compiler recipe in Wing41Delta. Keep the compiled objects on LEAN_PATH and use the same Lean release and mathlib pin. From the object directory run:

```sh
leanchecker -v PairWingLight39
```

This receipt does **not** assert that the other 272 modules were freshly rebuilt or rechecked, nor that the official checker or all of H3 has passed.
