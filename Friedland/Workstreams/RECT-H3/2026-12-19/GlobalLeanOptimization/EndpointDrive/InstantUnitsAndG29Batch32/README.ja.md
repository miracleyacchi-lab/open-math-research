# Instant実装引継ぎ・長方形H3第4版

基礎資料: [先行の13欄仕様・厳密型](https://github.com/miracleyacchi-lab/open-math-research/tree/0516c12f5d1adcff67c67ddf776d10cd77a27446/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/G29TemporalAndInstantHandoff/Instant)。公式端点は H3Exact と同型の OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3。提出はしない。既存のKの再生は受入の必要がある場合に限り、今回の実装で不要なら行わない。

分類: **K** 厳格Leanと独立カーネルが同一ソースで合格。**I** 数学と具体的な入力が固定済み、Leanの実装・再生だけを担当可。**R** 数学的な補題または実入力との照合を高推論側で解消すべき。**B** 必要な別ユニットが未合格で主定理の再生を待つ。1つのファイルにK・I・R・Bが同居する場合も、主張ごとに区別する。Instantに渡すのはIだけ。Kは消費、Bは待機、Rは埋め草で完了させない。

| ユニット | K / I | R / B |
|---|---|---|
| NARROW-ROOT | 3欄の統合はK。公式向け定義済み根の適用はI。 | hThirdと残10欄の実入力はB。 |
| UPPER47-LATE | 終端・整除の既存合併はK。Lateの残差だけを取る消費側はI。 | 非整除の実行列証明はR。 |
| G29-TEMPORAL | 既存34/38、パック合同定理、8時点の合格範囲はK。固定入力の時点バッチはI。 | 元行列の疎・零成分の照合は箇所によりR。左右末端の非特異性を使う全4組はB。 |
| THIRD-ALLOC | 合格済み数値割当の既知バッチと巡回添字はK。具体型への橋はI。 | 実幾何のimport閉包待ちはB。薄枝、残負枝の全域被覆はR。 |
| CENTERED-PLAN | 固定幅の配送と同一Planの受理例、周期と全周収支はK。既知の容量入力から固定GridSpanへ渡す接続はI。 | 未照合容量やHall/positiveの全域はR。 |
| OUTER-SLOPES | 指定された局所定理の条件を実ラベルから供給する単位を照合。 | 全受信先、同一標点、全域への接続はRまたはB。 |

Lean 4.33.1、mathlibの固定版を変えない。作業環境では既存メモリガードと同じ上限を維持。依存版を混ぜない。各単位の最終宣言を #print axioms で調べ、propext, Classical.choice, Quot.sound 以外を追加しない。sorry、admit、native_decide、外部整数結果の公理化なし。研究用ファイルから公式提出条件への適合は別監査。
