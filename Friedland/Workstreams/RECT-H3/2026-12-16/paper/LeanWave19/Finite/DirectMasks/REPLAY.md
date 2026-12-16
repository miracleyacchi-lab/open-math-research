# Wave 19 — direct packed lane extraction

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Put the checked Wave18 Lanes packet and its imports on LEAN_PATH.
Replay with `lean -DwarningAsError=true -j1 -M3850 -o PackedLaneDirect19.olean PackedLaneDirect19.lean`.
The explicit Lean theorem `directMask_digit` proves that one word shift,
one sparse Boolean AND and one multiplication produce the mask corresponding
exactly to bit t (<W) of each W-bit coefficient lane. No independent transpose
witness or no-carry supposition is needed. `digit_small_mul` proves the
carry-free multiplication internally using the division algorithm.
This is a standalone arithmetic lemma. Its integration into a new
literal GridSpan certificate, and any runtime improvement, are not claimed.
