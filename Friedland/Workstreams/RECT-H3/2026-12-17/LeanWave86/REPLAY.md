# Replay

Run `python3 count_finite_fields.py` to reproduce the arithmetic scope counts.
The counts implement the exact finite field gates from the pinned Lean source.
The identity `E=ab-ceil(abc/(L+c))=floor(abL/(L+c))` is applied with positive
`L+c`. For each fixed pair, `E<=L+6` is equivalent to
`(L+7)*(L+c)>abL`, so the arithmetic audit never constructs a tensor.
Independently, the lower counts were matched by binary search over the direct
integer ceiling expression. This does not replace any Lean or kernel replay.
