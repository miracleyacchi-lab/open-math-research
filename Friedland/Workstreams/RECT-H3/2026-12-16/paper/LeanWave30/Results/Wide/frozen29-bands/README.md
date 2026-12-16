# Rational density at unbounded width: verified record data

Build after the companion core: WideRoster29 and WideQ2S29A0,
WideQ3S29A0, WideQ3S29A1, WideQ3S29A2, then WideRegistry29.
There is no data dependency outside the Lean files. Each certificate is
a typed derivation using the inductive Route constructors, not an oracle
or a numerical rank report. Compile with lean -j1 -DwarningAsError=true;
run leanchecker -v on each new module in the same environment for replay.

Theorems rows2 and rows3 prove the complete Record rosters at v=65,
13≤a≤24, qa<2p, p+3q<qa, p mod q ≠ 0 for q=2 and 3. The theorem cards
checks 72 and 150 rates; the two consecutive multipliers and all residues
give 288+900=1188 seed obligations. The roster proofs cover all these
rates, not merely sampled triples. Separately, the core proves that each
certified rate works for unbounded b at that density. This is not a proof
for all other rates, all smallWide, or outer.

Build WideFinal29 last (also imports MidSpareCritical). Its theorem
RectangularH3.Wide29.wide_small_denominator has **no proof or record
hypothesis**: for Strict a b c, 13≤a≤24, b≥65, L<c, 3b<E and
(b ∣ 2R or b ∣ 3R) it supplies SpanAt a b c, with the official R.
Integral rates come from grid_slice; the others use the two proven rosters.
