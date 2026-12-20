# 2026-12-20 精査・再開用チェックポイント

追記先: open-math-research / research/rect-h3-global-lean-plan-20261219。
第4版・統合稿および既合格の direct-Four 全域、第三ギャップ a=4 全幅、387形式、SIX_ONE は変更・再検証していない。公式提出なし。

- Third: `ThirdArchiveOutsideBoundsNext` は厳格Lean・独立カーネル合格。
  公式第三ギャップで Archive outside の未処理候補は (5,5,11),(5,6,12),(5,7,13),(5,8,14),(6,6,13) に限られる。既存実配置ルート用の二つの依存ソースを、元モジュールの逐語的 prefix として各々ビルド済み。候補数は他スクリーンとの重複を引く前。
- Spine: `SharedSpineSchubertNormalIncidence` と `SharedSpineFullMultibatchScalarCutoff` は厳格・独立合格。Schubert の双対接続と実余法線の接続であり、実配置上の例外多項式の非恒等消滅および式(4)の無条件化は別。
- Core: `FiveCoreDiffAALiteralReadback` は、固定検証をやり直さず元の11×8行列の全係数を実配置の余接行列に一致させ、合格済みの階数を輸送する。一般コア支配性は別。
- Poles: 予備行 Aug0 の追加チャンク28,32,36 が厳格・独立合格。予備行全体／一般 hit の同時実現完了とは区別。
- Queue: Lean 4.33.1、mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。共有ガード、Lean `-j1 -M3350 -DwarningAsError=true`、独立 `leanchecker -v`。許容公理は propext, Classical.choice, Quot.sound。ソース、原ログ、合格ソースSHAを保存。原稿の供給有無・未検証作業は別記する。
