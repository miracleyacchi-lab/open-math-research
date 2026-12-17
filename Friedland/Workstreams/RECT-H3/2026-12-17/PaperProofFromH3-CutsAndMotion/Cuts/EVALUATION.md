# FORTYEIGHT §3 の式 (8)

`CorrelatedEvaluationArchive133.lean` は CutParameter26、CutProducts26、EvaluationLoss27、
ChartEvaluation27 等の既存証明を依存順にまとめた再検証版。
名前解決が増える結合ファイルで `sum_apply` を2か所 `Finset.sum_apply` と明記した。
定理の仮定・結論や数学的手順は変えていない。

`chart_kernel27` は、基礎環上で代数的独立な実評価座標と、
同じ評価に依存・相関してよい切断のピボット表示に対し、評価の階数損失を
`Σ_i (q_i-l_i)*l_i` で抑える。別の標点を取り直すことは仮定しない。
`evaluation_loss27` では、最大独立評価行を先に選び、その座標を基礎環に
添加した後の残り座標を用いて、多項式消滅の損失を評価する。
公理監査は標準3種のみ。実際の平衡所有点への特別化と最終の階数矛盾は別。
