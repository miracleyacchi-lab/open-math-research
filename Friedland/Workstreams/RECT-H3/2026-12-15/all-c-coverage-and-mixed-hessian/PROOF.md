# RECT-H3: all third dimensions in a growing-aspect regime

The target is [official rectangular H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3). Work in the strict dimensions \(4\le a\le b<c<(a-1)(b-1)\), with \(L=a+b-2\), \(R=\lceil abc/(L+c)\rceil\), \(E=ab-R\). The following statements establish the original tangent and integer-grid conclusion in their respective domains, not the unrestricted target.

1. [ALL_C](ALL_C.md): all eligible \(c\), throughout either \(b/a\le1.1,\ a\ge22500\) or \(b/a\ge1.1,\ a\ge6400(b/a)^3\). This combines the G23 construction for smaller \(c\) with the all-rank Gale exclusion for larger \(c\).
2. [TRANSITION](TRANSITION.md): every \(c<L\) in the stated quadratic and cubic bands. In the whole canonical \(s\ge60\), \(L\le(\lfloor s/2\rfloor-3)s(s-1)\) regime, only a window of at most \(6s\) integer residuals is unresolved by this combined argument. Other workstreams can cover some of that window.
3. [LOW_C](LOW_C.md) and [LOW_C_5_2](LOW_C_5_2.md): independent of the type of Gale obstruction, low c is covered at all 2b<=5a and at a>=27, b<=3a. A proved unbounded part plus finite exhaustive assignments and actual tangent-rank certificates.
4. [FREE_M](FREE_M.md): a negative-budget theorem for an arbitrary admissible number of shared exceptional labels. The direct finite replay tests the allocation and does not assert full rank for the example matrices.
5. [RESIDUAL](RESIDUAL.md): an unbounded perfect-budget family outside the named negative-transfer gates. Not a counterexample to H3.
6. [MIXED_HESSIAN](MIXED_HESSIAN.md): all-rank exclusion for c >= 200 b²/a and E >= 2L, without separate aspect growth or k<a-1. Provides a necessary mixed-product test beyond this application.

See [dependencies and parent snapshot](DEPENDENCIES.md), [replay](REPLAY.md), and [ledger](LEDGER.md). Earlier equality layers, \(c=L\), and the contained Gale branch are used where applicable, not re-proved. No result is asserted for all unrestricted negative budgets or all noncontained Gale obstructions.
