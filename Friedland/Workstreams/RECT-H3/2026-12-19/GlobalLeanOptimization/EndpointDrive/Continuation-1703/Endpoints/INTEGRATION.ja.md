# 現行の公式根と高欠損の合成順序

根は `RectangularH3.Backwards107.official_after_a17_fifth_d9_and_d7_1104 :
H3Exact ↔ Ends scopeAfterA17FifthD9AndD71104`。合格済み端点 witness が新たに供給された場合に限り、Continuation-1624/Endpoints/generate-cut.py をその受理レシートと型に合わせて使う。BAND/D8右端の現行ScopeとCapは凍結。今のScopeに新たに追加する候補はそれぞれ `(13,13,95)` と `(13,38,375)` の右端のみ。前回の同時import試験は左逆またはD8全腕を含まない。

## 高欠損は数学的証人と計算資源を分ける

`Valid sharedSpineCase3aHighHit0848` は受理、公式最新根への実適用は未受理。隔離した軽量再リンク後も従来の二importヘッダだけで厳格ピーク3,470,540 KiB、実本体3,470,856 KiBで停止、独立未実施（Continuation-1248の記録）。今回、同じ負荷試験を再走しない。

`afterHit_factor_1015` と `afterHit_swap_1015` が既受理。正確な結論は **同じ基底 P からの二連続切断**について
`afterHit (afterHit P u) v = afterHit P (fun a b c => u a b c ∨ v a b c)`。
最初のScopeは自分のCapを含み、新Scopeの包含が次Capを保証するため。任意の異なる基底や最初のCapを取り去る主張ではない。したがって順の交換・包含する狭い切断の吸収はこの定理で説明できるが、元の幾何の推移的importが減るわけではない。

供給側の高欠損条件とBAND、D8、G29固定入力の非交差は `fixed_certificate_targets_outside_high1312` と `rank437_d8_outside_high1312` の既受理範囲に限る。高欠損の合成不成立をこれら3証人の障害に数えない。D7/D9・A17/Centeredを高欠損Validで代替して落とす案も採用しない。legacy依存を含んだ単なるmoduleラッパーはLeanが拒むことが前回実測済み。

後続で選べる真正な依存削減は、個別に読み込むScope定義とその証人型を、診断や重い幾何再輸入から分離し、必要な宣言だけを使う別の正しいLean実装を得る場合に限る。各射影・Cap・既受理証人を保持した実合成が厳格と独立で通るまでは「別の候補」として扱う。ここでは根に手を加えていない。

## G29の形式は現行根の実残存義務

今回新規に `G29PilotScope1703.lean` を受理（strict 5.298秒 / 3,385,332 KiB、独立3.460秒 / 2,948,468 KiB、3標準公理）。

- `g29_pilot_live_1703 : Strict 25 47 75 ∧ scopeAfterA17FifthD9AndD71104 25 47 75 ∧ Cap scopeAfterA17FifthD9AndD71104 25 47 75`。
- `g29_fixed_rank_iff_1703 (c : ℕ) : expected 25 47 c = 608 ↔ c = 75`。
- `g29_goal_of_current_ends_1703 (h : Ends scopeAfterA17FifthD9AndD71104) : GridSpan 25 47 75 608`。

最終消費に必要な具体的形式はこの1件。右端候補を正式にScopeへ照合したので、別の根での算術監査に頼らない。936合格や上の含意そのものは無条件GridSpanでなく、G29 cutoffの証明とは区別する。三系列用のgenerate-cut.pyは正式な端点のsource/olean/strict/kernel受理が揃って初めて消費側を生成する。今回は切断を生成・検証していない。
