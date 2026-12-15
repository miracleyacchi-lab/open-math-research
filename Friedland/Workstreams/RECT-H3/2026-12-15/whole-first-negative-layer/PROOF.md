# Complete first negative layer

**M+C.** In the strict rectangular H3 domain, for any admissible dimensions with (E=2L+1), the true critical (r)-point tangent sum is the whole tensor space. No width, residue, slack, or extra rank condition remains for this layer.

[INTERNAL_CYCLES.md](INTERNAL_CYCLES.md) gives the infinite proof by internal receiver cycles, reverse incidence, and the complete intersection of true rank-one sections, including the extreme curve case. Its integer complement is exhausted by [enumerate.py](enumerate.py), leaving exactly eight small formats. Both [primal_a.js](primal_a.js) and [primal_b.js](primal_b.js) give literal full-rank original tangent matrices on all eight over GF(1009) with independent deterministic factors and pivot implementations. The respective ranks are 550, 840, 1190, 252, 378, 528, 702, 539. This proves exactly the finite complement, not a claim of numerical evidence for other dimensions.

Actual full rank in the infinite part and nonzero integer minors in the finite part both give the prescribed small integer-grid witness by the pinned bridge. This closes one complete negative layer and **does not** solve (E\ge2L+2), general noncontainment, or all H3.
