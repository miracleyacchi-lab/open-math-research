# Erdős #1052 | Integrated continuation, 2026-12-14 JST

This checkpoint continues the [previous integration](../astra-ultra-integrated-20261214/README.md), already filed at [fe988e85](https://github.com/miracleyacchi-lab/open-math-research/commit/fe988e85f5e755ea36e0d668e242700bc3f5fa75). It distinguishes paper proofs (M), exact certificate-dependent proofs (C), bounded regression tests and unresolved goals (O). Neither a Left to Solve submission nor a Lean kernel acceptance is claimed.

## Research continuity

The last pass inventoried all 3,888 Erdős-subtree paths at d35436ee and scanned the complete Markdown/text corpus. This pass used that audit rather than re-running older certificates; at the initial updated e9b3664d snapshot there were 3,911 tracked Erdős paths. The prior 31-base theorem, full odd-hub growth and paired transfer, even-five terminal obstruction, global exponent staircase and [new mod-59 study](../mixed-order-mod59-20261214/PROOF.md) are separate results. The latter is a surplus-leaf theorem for a subset of exponent primes, not a universal absolute bound. This is a cumulative inventory and focused proof comparison, not a claim that all prior arguments were re-proved or all external literature exhausted.

Primary context: [Subbarao–Warren](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/unitary-perfect-numbers/741FD190AF22FFAC67645BCB29324531) (evenness and fixed-component finiteness), [Graham](https://www.fq.math.ca/Scanned/27-4/graham.pdf) (squarefree odd part), [Wall](https://doi.org/10.4153/CMB-1975-021-9) (fifth known example), [Hargrave v2](https://zenodo.org/records/24734755) (source decomposition and near-squarefree cases; reported Lean square and cube results are not a proof for unbounded exponents), [Maciejewski arXiv](https://arxiv.org/abs/2605.20475v2) (bounded box; not absolute finiteness) and [corrected certXiv work](https://certxiv.org/abs/certxiv:2611.00005) (small binary exponents and explicitly conditional larger-box argument). No global 3-Higgs assumption is imported. [Original problem](https://lefttosolve.com/p/Erdos1052.erdos_1052) and [literal H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2) remain open.

## 今回の成果

| 方向 | 証明した範囲 |
| --- | --- |
| [五進森の境界面積](FIVE_FOREST_FRONTIER_AREA.md) | 任意の親先行順序で (e−X) log₂5 ≤ A+o(Y²+A)。一葉の商森、または境界面積 A=o(Y²) なら e=o(X²)。部分空間定理による非有効な漸近評価。 |
| [全成分の滑動窓](ALL_COMPONENT_SLIDING_WINDOWS.md) | 供給付値に応じた重なり窓の高さ評価。後続平均が一定比以下なら log₂ n=O(2^k/k^η)（k=ω(n)、η>0）。その平均条件を全解については証明していない。 |
| [奇ハブの円分群移送](ODD_HUB_PAIRED_TRANSFER.md) | 全奇ハブで L≤κR+G log₂(31Z/G)。外向き移送だけから有効スケールに対する漸近下界を強化し、少頂点・低移送の同時条件下で指数集合の有限性を示す。 |
| [円分群の複数指標](FIVE_PACKET_CHARACTER_OBSTRUCTION.md) | d の全素因子が 2,3,4 mod 5 なら十分な付値で一葉を排除。u 全体がこの合同類なら ω(u)→∞ で L₅≥(2−o(1))τ(u)。1 mod 5 の素因子を一般には扱わない。 |
| [二葉の場合の平方因子](TWO_LEAF_EXACT_SQUARES.md) | 未知解には q≤2741 で指定合同条件を満たす厳密な二乗因子 q²∥n が必須。前回の31素数の例外とは異なる素数を強制する。 |

## Reproduction

Run the five `erdos1052-ultra-r2-*.py` scripts with normal Python 3. [Verification log](VERIFICATION.txt) and [checksums](SHA256SUMS). The analytic paper and sliding-window theorem do not rely on regression samples. The odd-hub transfer reuses the previous [12-row certificate](../astra-ultra-integrated-20261214/erdos1052-h2-check.py).

**未解決：** H2 の二進指数の一様上界、少葉の場合の残る例外、多葉の一般問題。現時点では完全証明ではない。
