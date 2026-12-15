# RECT-H3: four-row interpolation and radial period extension

Target: [strict rectangular H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3). The results below give the original genuine tangent and bounded integer-factor witness, not only a dimension comparison.

1. [EVEN_FOUR](EVEN_FOUR.md) proves **all strict four-row formats of even critical rank**. A genuine two-plane degeneration yields a polynomial-bin system. A cyclic polynomial matrix controls the exact cut transitions with arbitrary rounding; the finite arithmetic and matrix tests are supporting regression, not an inference to larger formats.
2. [ODD_FOUR_GATE](ODD_FOUR_GATE.md) proves the odd-rank formats meeting a sharp sufficient two-plane budget inequality. It also supplies an infinite family where that *particular* inequality falls short by one scalar constraint; this is not an example of tensor-rank failure.
3. [RADIAL_EXTENSION](RADIAL_EXTENSION.md) proves unbounded perfect negative families, including the old \(L=211n,Y=130n\) obstruction to bounded disjoint clusters. It builds a base component and extends its actual tangent rank by balanced pinning and genuine exterior radials, period after period.
4. [GENERIC_PINNING](GENERIC_PINNING.md) removes the internal-basis restriction from the *extension mechanism* under explicit sparse support and incidence conditions. The genericity claim is proved by a surjective normal Jacobian, not a parameter count alone. It does not assert an initial witness for arbitrary residues.
5. [POSITIVE_T45](POSITIVE_T45.md) finishes every canonical positive layer at t=4,5. With G31 this covers all canonical positive layers t≥4.

The still-open cases include general primitive blocks, negative budgets outside covered families, and the remaining odd four-row budgets. No Lean or official acceptance is asserted.
