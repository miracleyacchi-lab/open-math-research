# Actual many-low G59 graph and lift, checked addendum

`ManyPair.actual_many_graph` supplies the actual incidences, degrees,
labels and isolated donor edges for 2≤ell, 2ell≤a, 4≤a, 4≤k and
2r=a*k+(a-ell). The low rows are connected by one cycle through the
reserved slots. Remaining edges pair vertices in distinct parts.
The proof builds the graph; it does not assume it exists.

`ManyPair.hard_width_many_grid` uses the earlier checked actual
Jacobian lift to get GridSpan at (a,b+2,c+2) and r+a, from an old
ComplexSpan witness and k+1≤b≤c, b≤2*k, b+c=2*k+(a-1).
This is the stated inductive step, not an unconditional initial
witness or the proof that every strict short-axis tuple meets the
arithmetic gate.

Replay after `ManySlots`, `ManyEndpoints` and the main Short package:
compile `ManyGraph.lean` and `ManyPair.lean` in that order, under the
same Lean 4.33.1/Mathlib pin, using separate Lean processes with
`-M3072 -j1 -DwarningAsError=true`. Both final theorem axioms were
checked; no `sorryAx` or added axioms.
