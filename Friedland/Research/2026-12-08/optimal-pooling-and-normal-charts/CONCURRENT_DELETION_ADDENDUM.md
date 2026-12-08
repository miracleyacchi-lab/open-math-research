# 並行追補: exchange-deletion-incidence

2026-12-08。読み取り対象は `origin/main=ce07937ac4a9ef888341b69c2840fbc3ba2a75ef` の `exchange-deletion-incidence/PROOF.md`、`AUDIT.md`、`ExchangeDeletionBudget.lean` と root import。リポジトリ変更、追加テスト、CI 再照会なし。これは緊急統合のための主張範囲・依存関係の比較であり、全幾何証明の独立再実行ではない。

## 定理と仮定

先行 `exchange-symmetric-pencil` の paper-level maximal-block theorem に依存する。`a≥9,m≥a`、`r=ceil(am²/(a+2m−2))`、`σ=r(a+2m−2)−am²`、`δ=(m−1)(am/2−r)`、`n=a+m−1` とする。`K=ker S₀`、`Q=coker K₀` なら `dim K=δ+σ`、`dim Q=δ`。新しい一様 reserve は

\[
\ell=\begin{cases}1&9\le a<100,\\\lfloor a^2/128\rfloor&a\ge100.\end{cases}
\]

一般の**同じ**因子 `x_i,w_i` に対して、任意の `ℓ` 本以下の mark を削除しても `S₀` は全射である、という主張である。解析的範囲と890件の有限剰余を用いる証明で、固定次元では全 deletion の非空 minor-open を共通因子空間で同時に満たす。

補集合の `S₀` 全射は `K→⊕_{i∈I}E_i` の全射と同値である。この reserve と非零交代形式の階数が少なくとも2であることを使い、任意の固定 projective closed `Z⊂P(Q*)` が `dim Z<2ℓ` を満たせば、一般 slope の第一 jet が `Z` のすべてを検出する、という incidence 結論を得る。従って一般に

\[
\operatorname{rank}H(U)\ge\min(\delta,2\ell),\qquad
\operatorname{rank}J\ge am^2-\delta+\min(\delta,2\ell).
\]

また全 slope にわたる像の和は `Q` である。これは共通左 kernel が零であるという結論で、単一の `H(U)` の全射とは異なる。

## なぜ原問題が残るか

全 `P(Q*)` の次元は `δ−1` であり、一般には `δ>2ℓ` なので上の incidence estimate は全 conormal を検出しない。加えて各 actual slot には二つの kernel 方向があり、任意の `j` 本に支持された slope は `rank H≤j(n−2)` を満たす。補集合 `S₀` が全射であれば `jn≤δ+σ` だから、`rank H≤δ+σ−2j`。特に perfect budget `σ=0,δ>0` では、その独立射影の使える support のみで第一 jet 全射を証明する方法は失敗する。`j=0` も階数0なので全射でない。**これは手法の制限であり、原テンソルの defect ではない。** overlapping mixed slopes または全 `P(Q*)` に及ぶ sharper incidence estimate、さらに一般 `H(s)` の一様全階数はなお未解決である。

今回の normal chart の像次元公式、donor の pooled actual arms とタグ数・capacity theorem、cuts の全容量成立とは直接の定理重複はない。normal chart からこの `H(U)` への橋はまだ要り、donor の一般 allocation は未解決であり、cuts だけでは noncancellation を保証できない、という前の reconciliation の結論は維持される。新 reserve と support obstruction はその残件をさらに具体化する。

## 検証の範囲

監査記録は890件の剰余、39890件の追加算術 control と、5組の実際の format–prime 検査を報告する。最後の1組は timeout で成功に算入していない。この照合では再実行していない。

新 Lean モジュールは **1本の算術補題** `exchange_support_deficit` のみである。仮定 `2≤n`、`jn≤δ`、`rank≤j(n−2)` から `rank+2j≤δ` を導く。幾何からこの仮定を得る部分、deletion reserve、incidence theorem、原予想は形式化されていない。root import は存在する。監査文書自身は新CI未確認・local Lean/lake なしと記しており、この追補では CI を照会していない。旧成功 run をこの新モジュールの検証証拠に転用しない。

固定 SHA256:

- `PROOF.md`: `f0dda22f5714eee6d2ae6b5139c0803b39a2aaadbf43ebf5f89e557a5022fa98`
- `AUDIT.md`: `a9fd8d07a376cac3b3d7954e21d3a5cacbcb9d8cd2c230cb5dae03dddc960b11`
- `ExchangeDeletionBudget.lean`: `c4fdb4effc8de163d07230e6bb642dbe8660cde3e20660904bd827cb225b5e74`

この並行 prefix と import・台帳を保存して今回の成果を追記する。親命題は OPEN のままであり、一様な full-format 解決や公式受理の追加はない。
