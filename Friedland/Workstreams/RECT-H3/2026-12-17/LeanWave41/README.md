# Rectangular H3: early-region closure and further checked witnesses

- **Early:** `RectangularH3.Middle29.Early.first_band39` covers every strict triple with `13 ≤ a ≤ 24`, `a ≤ b ≤ 64` and `c ≤ a+b+2` (11,296 triples). It produces the actual bounded integer-grid witness at the expected rank. The theorem fills a bounded portion of the `PaperInputs.early` field, not that whole field. The 59 formerly exceptional rows have individual witnesses and are consumed by the universal proof. See the terminal Lean source and its warnings-as-errors log, axiom report, ordered dependency inventory and roster cross-check in [Early](Early).
- **Small axes:** [Two further unbounded families](SmallAxes) have actual grid witnesses, with side hypotheses given in their statements. A separate Lean environment replay checked the named outputs and 2,187 declarations from 129 project modules against imported libraries. This is not a fresh library rebuild and not the official checker.
- **Middle:** [Two additional compressed witness batches](Middle) add 4,157 strict triples to Wave40's 4,361, yielding 8,518 for these batches. The scoped wing47 remainder is not a global unresolved count.
- **Long:** [MixedTerminal40](Long/mixed-terminal/README.md) proves actual GridSpan for all offsets in its stated balanced negative-budget regimes. Terminal compilation passed; do not infer full long-axis coverage.

Full formalization, fresh end-to-end replay and official acceptance are still open. No changes to either H2.
