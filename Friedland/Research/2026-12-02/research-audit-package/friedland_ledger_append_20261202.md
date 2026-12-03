
## 7. 2026-12-02 手動研究：過去成果の再監査と固定長方形帯

**元Friedland予想は未解決。** 現在のPR #169348 は open/merged=false、提出head `8d17c3c15051e77a943e28d1aa026e2736fbb73d`。本セッションで取得したコミットstatusesは0、公式受理未確認。共通索引・旧45ブランチ目録と元private Spans/Border/Grid.LocalSpan/growを突合した。目録の取得は全証明の再検証ではない。今回のLeanカーネル実行なし。

### F-015 — 第一軸4の明示的二値基底全幅 (M/C、Lean P)

[数学的証明・検証コード](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-a4-explicit-linear-20261201/diagnostics/friedland-a4-binary-explicit-20261201)。基底5点の36×50接空間がGF(2)で階数36、6×5余因子の正確な恒等式 D(h)=h^5(h+1)^2 を再計算。P_l/Q_lの閉じた帰納式により、全m≥3でr=2m−1、係数上界max(1,m−3)を示す紙上結果。a≤4は原論文側で既知の範囲である。完全な一般Lean proofは未受理。

### F-016 — 固定 (7,9) 長方形臨界帯 (M/C、Lean P)

[証明書・検証コード](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-seven-nine-critical-strip-20261201/diagnostics/friedland-seven-nine-critical-strip-20261201)。c=9..25の17件GF(2)とc=26..47の22件GF(3)、計39内部幅にr=ceil(63c/(c+14))で全行階数の有限証明書。今回は両領域とも独立の算術実装で再計算し成功。c=48は既知境界定理。旧F-011を包含、二重加算しない。全幅を一体化するLean kernel proofと上流承認は未確認。

### F-017 — 第一軸8全正方形幅 (M/C、Lean P)

[原稿・25有限証明書・検証コード](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-eight-square-all-m-20261201/diagnostics/friedland-eight-square-all-m-20261201)。8≤m≤32の25形式GF(2) full rankを再検算（最下位ビット消去はm=28まで終了後計算時間で停止、m=29..32は別の最上位ピボット版で完全検証）。m=33の正確な原Grid.LocalSpan 72×74 GF(3)階数72、m=34の直接9248×9500 GF(2)階数9248、幅33→35の原Border 1088×1108 GF(11)、幅34→36の原Border 1120×1140 GF(11)、Cross(8,2,8)の32×32 GF(11)を再計算。原private growと組むことでm≥33の全幅へ繋ぐ数学的構成。厳密なLean統合は未受理。

### F-018 — 新規：固定 (8,8) 全臨界長方形帯 (M/C、Lean P)

[証明全文・係数・検証コード・ログ](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-eight-eight-critical-band-20261202/diagnostics/friedland-a8b8-critical-20261202)。8≤c≤49で grank_C(8,8,c)=ceil(64c/(c+14)) の数学的証明。内部41幅8..48をr(c)が一定の24極大区間に分割し、各区間最大幅の24有限接行列を23件GF(3)、幅42のみGF(5)で全行階数まで厳密確認。幅42は2688×2784、階数2688；探索時のC++右端行消去に加え別のC++左端列消去で再現。23件GF3は発見時MSB順とは異なるLSBピボット・行順で全件再検算。各区間の残りの幅は第3軸射影の全射性で証明し、c=49は元の臨界境界定理。係数0..4は bounded integer の許容域に収まる。**正方形だけの現在のH2とは異なる長方形の別ターゲット**なので、上流の元問題へ接続するLean proofを今後作る必要がある。新規GitHubブランチ最終研究commit `34bc92712a6f445f99f2b0accb5ca2abdbb40e1f`、リポジトリに文字通りの全係数JSON、標準Python+ C++17 verifier とログを保存。正準JSON SHA-256 `18b3c3a16b65799b1b6bb3e23a68d8a8e3c396f0cc7ae2ce3943566d9c51a5b8`。再現: cd diagnostics/friedland-a8b8-critical-20261202 && python3 verify_24_anchors.py。成功表示: ALL_24_ANCHORS_EXACTLY_VERIFIED。Actionsの取得結果は0 runsでCI成功の根拠にならない。Lean未受理、原予想未解決。

**継続課題**：7-slice H1の12個の有限仮定→原Lean定義の完全接続、8-slice全幅の正式カーネル証明、a≥9および任意a≤b≤cの帰納的な非欠損証明、長方形帯の上流の正確な対象への接続。単なる有限探索の延長では無限のFriedland予想は閉じない。すべての成果でM/CとK/L/Uを区別する。
