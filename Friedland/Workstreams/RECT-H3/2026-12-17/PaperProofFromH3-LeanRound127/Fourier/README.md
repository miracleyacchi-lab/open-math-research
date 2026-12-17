# Stationary Fourier: corrected legal capacity and exact allocation

This numeric Lean leaf is distinct from the geometric injectivity needed by MixedContactStationary.stationary_of_codedSecond. It formalizes the corrected batch-capacity step in the fixed papers STATIONARY_48_REPLACEMENT.md and STATIONARY_FOURIER.md.

- \(L=a+b-2\), \(E=\lfloor abL/(L+c)\rfloor\), \(R=ab-E\), and \(q=\lfloor E/b\rfloor\).
- From \(qb\le E\) and \(E(L+c)\le abL\), the product bound is \(q(L+c)\le aL\), **not** \(q(L+c)\le ab\).
- The full-width case divides the third axis into width-\(b\) blocks and a possible remainder. Otherwise put \(d=\lfloor b/q\rfloor\). Then \(q\ge2\), \(2\le d<b\), \(2b<3qd\), and \(qc\le aL<2ab\); consequently there are at most \(3a\) nonzero blocks of width at most \(d\). The surplus \(cE\ge b(R+3a)\) absorbs all blockwise rounding. This estimate works for \(a\ge10\), since \(\sigma<2R\), \(6R>3ab\), and \(L\ge b+8\).
- The theorem supplies positive legal widths summing to \(c\), exact base quotient \(\lfloor\lfloor eE/b\rfloor/e\rfloor=q\) at every block, each block capacity below \(R\), and assigned loads summing to the literal critical ceiling \((abc+L+c-1)/(L+c)\). These loads never exceed their respective capacities; sum preservation and each inequality are exact natural-number statements.

**Remaining geometric leaf:** the actual single-batch coded-arm independence (two conics, cyclic Fourier recurrence, deleting virtual directions), and its gluing on common marked pairs. Numeric capacity, even with exact loads, does not imply linear independence. No new verification of the full row-13 geometry or official H3 acceptance is claimed.

Replay with the pinned Lean/mathlib environment via ./run.sh. The compiler and kernel checker both run under the shared lock; compile uses one thread, a memory bound, and warnings as errors. Logs identify the checked declarations and axioms.
