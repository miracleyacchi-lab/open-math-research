# Actual projected arms for the H partner test

Write H for the positive-deficit datum, q = floor(m/l), and let Seat
consist of all non-marker positions. A signal consists of two columns
on Seat. The two pulses have orders q+3 and 3.

At a requested bin j the short pulse read two places before its
marker is exactly 1 at j and zero in every other bin. Thus one
short-pulse vector can cancel a prescribed list of constants across
all bins. To produce the degree-zero monomial multiplied by the
required offset power, use the short pulse at distance 2−offset.
For a positive degree r use the long pulse at distance
q+2−(r+offset). Its off-bin values are constants, so cancel them
as above. Its on-bin value at zero vanishes and is not changed by
this cancellation. Summing these constructions over every bin
containing a fixed coefficient gives the simultaneous `column`
formula, including every shared endpoint.

The derivative is the literal reversed moment of the divided
differences against the regular columns. Reversed duality gives the
pulse sum, with both degree cutoffs checked (`extract`). The two
direct arms use the last two bins in the initial segment. Triangularity
and the guard inequalities prove their evaluations and show that
they add zero to every derivative pulse. Thus `realize` gives a
single pair of actual projections for which every derivative row is
the wanted bin row times a common scalar and a nonzero slope power.

Assume the scalar model is injective (`sound`). Scale each direct
row by its nonzero seed coordinate. Vary the prescribed direct-row
leakage by one common nonzero pencil parameter; the already verified
finite-dimensional pencil theorem preserves injectivity. Multiply
the derivative rows by their nonzero pulse scales. The resulting
array is exactly the derivative and direct evaluation of this pair of
projections, not a list of independently postulated linear rows.

For partner s and its designated regular twin let U_s be the pulse
row of the first marker at the twin. Let V_s be the first direct
row at the twin plus ε times the last-coordinate row. Choose one
nonzero ε by a second pencil varying only the indicated partner
rows. At each partner the direct U_s constraint and the first
corrected pulse row imply that its single shared omission scalar
β_s is zero: the regular marker weight is a power of a nonzero
slope. Evaluate V_s at the regular twin and subtract that twin's
first direct constraint. Dividing by ε yields the independent tail
test. All direct, derivative and tail equations now fall under the
same injective pencil. This proves `partner_solution` for the
actual projected arm and partner coefficients.

This last theorem is conditional on the scalar sample array being
separating. Its proof neither assumes nor proves a generic full-rank
tangent theorem. Constructing the scalar trial for every allowed
datum, and the separate G direction, remain independent obligations.
