# A17 第三ギャップ、現行根への直接接続

- 起点: `RectangularH3.Backwards107.official_after_higher_static_budget_2018 : H3Exact ↔ Ends scopeAfterHigherStaticBudget2018`。19:20のCase3a高欠損、広幅平方根と既存の閉包を維持。今回の起点にt=0まで実消費。
- b=58–60, c=b+18（R=503,512,520）の旧19:20実Scope/Cap: 厳格6.279秒 / 独立2.497秒；RSS 3,140,940 / 2,681,644 KiB。既存割当の実接行列GridSpan: 厳格15.669秒 / 独立11.816秒；RSS 2,705,056 / 2,264,728 KiB。t=0非交差と公式切断: 厳格5.006秒 / 独立1.890秒；RSS 3,122,760 / 2,680,556 KiB。
- b=61–63, c=b+18（R=529,538,546）の旧19:20実Scope/Cap: 未受理。既存割当の実接行列GridSpan: 未受理。t=0非交差と公式切断: 未受理。
- 公式同値: `RectangularH3.Backwards107.official_after_a17_next5_2018 : H3Exact ↔ Ends scopeAfterA17Next52018`。公式合成に通った幅だけを除外し、scopeの生存・未合格ソース・実GridSpanを区別。
- t=0との非交差は `deficit ≤ 2*L` を利用。初回live論理は未展開の `Decidable` エラー（診断保存）、数学的却下ではない。既存の有効式・データは変更していない。
- `Cap full` を最初の `afterHit` が保持するので、現在残存する点を同じ幅のより大きい c から同一階数のみで新たに切ることはできない。新しい幾何の `Valid` を直接消費。既存CENTERED7幅・bandCheapは公式根祖先から重複適用しない。
- 公理は各厳格ログ。Lean4.33.1・M3350・厳格22秒・独立17秒・共有guard floor維持。公式提出なし。
