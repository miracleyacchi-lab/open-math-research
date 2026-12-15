# 共同研究台帳：長方形H3・等号層全面閉鎖と負予算の転送

対象: `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3`。2026-12-15 JST。作業開始時の固定mainは [6ab3e86c](https://github.com/miracleyacchi-lab/open-math-research/commit/6ab3e86c8de17628ab53c95c9e7d744efd87a86c)。共通台帳blob `24ec9dac192029d997824acad3077001dfccb72a`、証明追跡blob `a7f112f2b90733e3fd69918221e02e728381ac19`。公式定義、既存G1–G7、Gale排除と接触原稿を照合。既存H2は再導出していない。

- **B1 完了 / M。** [証明](PROOF.md)。厳密長方形H3の全等号層 (E=t(L-t+1)), (2≤t≤a)。特に従来の丸め予算不足 (uL>tc) も含む。単点群・中間サイズ群・(t) 点群を同時に使う。外部順序星の階数別損失を上から抑える補題、橋渡し、煮詰めた整数割当を経て元の接空間を全射にする。
- **B3 一般局所定理 / M。** [単一負群](NEGATIVE_TRANSFER.md)、[複数負群](MULTI_NEGATIVE_TRANSFER.md)。一つの正の残余へ、負の予算差に由来する追加条件と通常交差条件を、同一の係数・実際の接空間の行関係から同時に移送。単独では (s+t≤a) の範囲で厳密最大階数。複数群については矩形独立・最小階数条件の下で厳密最大階数。任意の多宛先へのふり分けや無条件の大域割当は主張しない。
- **A1/A2/A3 追加排除 / M。** [圧縮支持](COMPRESSED_SUPPORT.md) で全階数 (p≥5) について (b<3p^2)。[包含型](BOUNDED_MACAULAY.md) と [算術排除](BOUNDED_EXCLUSION.md) により (k≥6, p<c) の包含型について (p>(4k-2)/3)。[局所接触](CONTACT_SHADOW.md) と [増大評価](CONTACT_DEGREE_FOUR.md) は包含を仮定せず (p≥211) で (6p≥5k)、かつ (c≥L) なら (9p>10k-6) を与える。いずれも (p) の絶対上界ではない。
- **C / 再現。** G7有限照合 90,112、B1算術 68,788、B1割当・橋・階数ゲート 2,615。旧丸め障害 ((9,12,13)) の元接空間 1,404 行について GF(1009)、GF(1013) の両方で全階数。負の転送には厳密有限体標本7件。包含型端点の式展開は有理式の記号計算。[手順とログ](REPLAY.md)。有限検証は上記の一般証明の代用ではない。
- **O。** 任意高階数の排除・絶対上界 A1–A3、任意の非等号層 B2、仮定なしの複数転送・配分 B3/B4 は残る。[公式H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3) の完全証明、Lean検証、上流提出・受理は未達。

Parallel readback: [the separate G8–G9 proof at e1cdfa28](https://github.com/miracleyacchi-lab/open-math-research/blob/e1cdfa28a9a6c21db3ed16d68f3d67195b771ed0/Friedland/Workstreams/RECT-H3/2026-12-15/all-equality-layers/PROOF.md) establishes the same equality-layer theorem by a different allocation. The present proof uses a trailing suffix, reserved bridge preloads and a descending packing; its independent replay is not counted as a second set of formats solved.
