# 長方形H3 09:07継続

基準: 829faba25ec85742a60c2b2494ac7f7816b2e504。第4版、統合稿、K合格済み成果を変更せず。公式提出なし。gpt-6.2-astra / ultra 6体に分担。

## 公式残存域の更新

第三ギャップの `(17,28,46),(17,32,50),(17,34,52)`：実割当から無条件 `GridSpan`、最新の前提範囲での membership と Cap、公式還元まで合格。

```lean
RectangularH3.Backwards107.official_after_third_wing_a17_first_ends_0910 :
  H3Exact ↔ Ends (afterHit scopeBeforeCase3a0848 thirdWingA17FirstHit0910)
```

幾何: 12.073秒（厳格）/ 10.249秒（独立）。公式合成: 4.217秒 / 4.197秒。宣言は標準公理 propext、Classical.choice、Quot.sound のみ。Case 3a の guard と互いに素。SIX_ONE・387形式は再検証していない。

## SHARED_SPINE

標準 `Complex.isAlgClosed` を供給する固定 Mathlib の不足 378 キャッシュを復元。既存幾何は変更なし。通常の `-M3350` では旧形式の幾何閉包と標準 Mathlib を同時 import する局所 supplier でメモリ上限。明示インスタンス・監査分離・非同期 elaboration 無効でも失敗（2.020秒、RSS 3,566,348 KiB）。旧形式 import を `module` から直接読むことは Lean 4.33.1 が拒否する。ヘッダーのみでも6.174秒で同じ上限。別方式の局所カーネル証拠は Diagnostic に分離し、通常 strict の代用または公式除外としない。

小欠損 `f=7,8,9` の既存出口に渡す算術と固定階数射影の4宣言は厳格4.832秒・独立4.237秒・公理監査2.425秒で合格。一般の実幾何と公式根は未接続。旧虹構成の import の復元と f=9 の6例候補（公式残存との交差前）を分けた。

## G29・BAND・HIGHER/FIVECORE

- G29 は時点232で境界・物理モーメント・Padéの同時一致を厳格/独立で確認。32時点の厳格117.116秒・独立61.609秒、guard/可用性待ち353.9秒（内訳の原因は旧ログのみから確定不可）。最初の行列にあと1850モーメント。固定34/38ブロックのまま。次窓232→264は11/22モジュールの厳格・独立合格を保存し、次はRows640。264の物理出口とは区別。密PLU・旧右バンク・時点別累乗は再開しない。
- BAND は Window0 の実係数 row 8/column 0 と、全物理行列の一致を仮定する第一 carry の一意性を確認。また物理Cの行10・11で既存核基底の自由座標から疎形を証明（2.911秒、独立3.119秒）。全係数一致・最初の窓間連鎖は未完成。保存 AN と核は再検証せず、左下135成分は個別検査しない。
- HIGHER/FIVECORE は固定コアと物理スロットでの t=0 実入力候補を保存。45秒で厳格タイムアウト、独立未実施。実コア負荷・同一可動 Z の微分・cross費用の接続が必要。既存の算術全件検証は停止したまま。

### 09:18の追加確定

G29の232→264が22/22モジュール合格。厳格118.028秒、独立66.257秒、guard 取得/可用性待ち328.062秒、保持186.073秒。同じ物理行列について `RectangularH3.Krylov.TemporalCompact01L.first_two_hundred_sixty_four_actual_joined` と `RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix264_physical` に到達。残り1818時点（32刻み57バッチ相当）。非特異性は未合格、34/38は変わらない。先行11/22記録は当時点の観測として保持。
