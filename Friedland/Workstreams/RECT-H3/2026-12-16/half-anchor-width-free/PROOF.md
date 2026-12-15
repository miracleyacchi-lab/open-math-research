# Width-free proof in the entire range 2E ≤ 3b

**M+C.** For every strict rectangular H3 format with \(2E\le3b\), \(E=ab-R\), the actual critical tangent map is onto and the prescribed bounded integer-grid witness exists. There is no minimum width. The inclusive upper boundary was already proved separately.

The four-row case and the short and diagonal cases are already closed. For \(a\ge11\) use the pinned shared-spine theorem at \((E-b)/b\le1/2\). Otherwise let \(5\le a\le10\), put \(d=E-b\), and note that \(2E\le3b\) is exactly \(b\ge2d\). The two new papers give:
- [Charged Schubert](CHARGED_SCHUBERT.md): \(b\ge2d+\max(a,6)\), with four exact genuine anchors after the scalar gate replay.
- [Movable companion](MOVABLE_COMPANION.md): \(2d\le b<2d+\max(a,6)\), with three exact genuine anchors. Changing the anchor among charts is an openness argument on the common irreducible parameter space, not an independent global choice for each label.

Their union is the whole desired strip. The seven named triples have exact full-rank compressed genuine Gale witnesses modulo 1009; the scalar tests themselves are not tangent rank tests. The literal full Jacobian then has a nonzero integer-coefficient minor of degree at most \(2abc\), which gives the official bounded grid value by polynomial interpolation.

The remaining long-third H3 problem still includes triples with \(2E>3b\) outside existing strips. The half-billion upper bound and all previously proven regions are retained.
