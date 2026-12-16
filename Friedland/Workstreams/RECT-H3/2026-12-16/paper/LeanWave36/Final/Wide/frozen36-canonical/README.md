# Canonical exact-rate gate for the official integer-grid statement

Dependencies: the checked WideHighRates36, WideDilatedFinal36,
WideSymmetricFinal36, WideBackFinal30 and WideRampFinal35 chains.
Build order: WideLowRates36 and WideReducedRate36, then WideCriticalRates36.
Axial symbols always refer to Strict parameters. Put R=expected,
g=gcd(c,R), q=c/g and s=(R−c)/g. The module proves q≥1, s≥1,
gcd(q,s)=1, qR=(q+s)c, and q|r iff c|rR; the distinction between
a scaled denominator and the primitive one is not a premise.

**Uniform all-rate gate.** canonical_cutoff gives actual GridSpan whenever
a≥(q+1)s+2 and b≥(q+1)^2. No upper bound on q or s, minimum first axis
beyond Strict, or height residue class is imposed. The high branch
s≥q≥4 already works at a≥qs+2 without any extra b gate. For s+2≤q
only b≥(q+1)(q−s) is needed at the same low height cutoff. The boundary
q=s+1 uses three exact strips, not an extrapolation.

**Sharper wide gate.** For a≥13, b≥2a, window_grid proves GridSpan if
q≤4 or if a−2=e·s+q·k with e≥1, k≥0 and the following additional
conditions only in the case s<q: e≥2 and b≥e(q+1) at q=s+1, or
b≥e(q−s) at q≥s+2. The proof works with the true critical rank and
transfers to the actual SpanAt conclusion in wide_span. In particular
it applies to smallWide and outer wherever this arithmetic test passes.

Neither gate is claimed necessary. General parameters outside these
tests still require a different construction or another proved gate.
No completion of an entire PaperInputs field is asserted.
