# Affine scaling plane of the actual restricted Hessian radical

**M / Lean, RectangularH3.FortyEight.Mixed.** Under only the actual left-kernel
equation JᵀT=0, not a maximal rank or general-position assumption,
scales_in_radical puts the subspace A={(αx,βy)} inside the affine pair
Hessian radical on ker D. Concretely scales_D gives D(αx,βy)=0 from
α+β times the third-axis equation; scales_H gives H(αx,βy)=0 from
β times the first and α times the second. These identities use the
literal contractions from MixedContactLocal. With x,y nonzero, scales_two
proves dim A=2. This supplies the local scaling step of
d6821a71:uniform-high-rank-contact/LIFTS.md lines 5–22 used in
58927f72:fortyeight-and-hall-windows/FORTYEIGHT.md §2.

**C.** Lean 3.959 s / 2,447,552 KiB RSS; leanchecker 2.449 s /
2,130,776 KiB, standard three printed axioms only. REPLAY.md resolves
the split locations of the MixedContact dependencies from commit 86cd1d6.

**O in this packet.** Passing modulo all radial labels needs a separate
transversality argument. Neither existence of a nonstationary direction
nor simultaneous global contact ranks follow. This is not a new closed
PaperInputs field.
