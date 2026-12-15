# Evidence and comparison

Research base reviewed: `5509256661a2cf8821fc010142925b58d8e00cc4`. [Exact target](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3); official reduction [PR #186426](https://github.com/lefttosolve2/open-math-agents/pull/186426) is not acceptance of a proof. We reuse the exact official fixed witness quantifiers and maximal-minor interpolation. This construction uses unequal or coupled first-axis slices, not independent second or third arms for the matrix of crosses.

Compared the prior [exact-rational conormal route](../exact-rational-conormal-interpolation/PROOF.md), [odd independent-point widths](../odd-endpoint-capacity-and-virtual-slots/ALL_INDEPENDENT_MARKS.md), and [pole multi-donor route](../pole-multi-donor-rounding/PROOF.md). The latter's p<b hypothesis does not include the displayed stress family: in the original order p=ab−r−(a+b−2)=m³−2m²+2≥b. The comparison is not a priority claim or a catalog-wide re-verification. Main arguments are symbolic and do not rely on a finite sweep.

Primary references for the surrounding problem: [Friedland](https://arxiv.org/abs/0805.3777), [Abo–Ottaviani–Peterson](https://arxiv.org/abs/math/0607191), [Chiantini–Ottaviani](https://arxiv.org/abs/1103.2696), [Blomenhofer–Casarotti](https://arxiv.org/abs/2312.12335). Near-threshold generic rank results are not assertions at the exact critical count.

Finite arithmetic controls (independent of the symbolic proof), run `python3 replay.py` with NumPy:
- (9,9,32), K=6: two cyclic offsets 216/270; three offsets 270/270.
- (5,9,15), K=5: e=2, 100/100; with two extra first-axis arms, 90/90.
The checks form the literal first-order cross matrix, not a matrix with independent coefficients per ordered pair. GF(1009) checks only; no Lean or official checker.
