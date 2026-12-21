# 0330 G9：実占有非平坦の再開

基準 37262c215f3609d7df60dfcd04c972099412ed9e。旧0245 G9Budget 14件の
受理とP37を維持し、G29・D2等の再計算はしていない。新規公式除外は0。

## 復旧した既受理依存
固定SHAから Continuation-0005/0027/0113/0134/0203/2342 のG9アーカイブを
照合復元。分割数はそれぞれ4/2/4/1/6/9（0134 は単体）。
旧 0203 の unsplit URL は404だが `.part00`〜`.part05` の連結
SHA-256 は `3b5d66b8742029b23f577069e51fc4406b28d4c43191ed670515d3779b5bdfc5`。
旧オブジェクトは対応する 0005/0027/0113/0134/0203/2342-PINS と全一致。
旧ログ/証跡を新規成果として数えない。元 `/tmp/h3-g9-receipt-1159-*/Verified`
は消失しているが、今回の純算術 prefix に不要。Lean/Mathlibは ENV.md の
コミットで復元済み。実 chart の追加旧依存は、1552/1759/2258/2320、1522/1854/2232/2123/1732/2018、
1445/1312/1353/1828/1920/1624、1331/1422/1703 の原アーカイブも
連結SHAで照合・復元済み。読める Lean source の再帰走査105モジュールでは
欠損 object 名は `ThirdG9BridgeCost` のみ（五つの1312宣言は元アーカイブに
object はあるが、同梱sourceが無いためその先は静的走査未完）。
これは実 import 全閉包の受理ではない。 `ThirdG9BridgeCost` の
原オブジェクト/原受理と実 import の照合が済むまで最終 consumer を
実行しない。

## 今回の実装
- `ThirdG8AffineStep2342`: rank-zero tail を含む既存の二つの重み付き
  端点比較。受理は対応 `.accepted` と原ログ。これは実hPayそのものではない。
- `ThirdG8ActualAffineMargin0203`: 新しい抽象DPや符号付き経路を作らず、
  既受理 `G8LabelRankRoute0027` に直接帰納する。元の chronological flags
  と gains0/1/2 を同じまま保つ。後続 `g8_partial_star_dp_margin0203`, `g8_actual_slope_step0203`,
  `g8_actual_all_ordinary_mass0203` まで厳格＋独立＋標準公理で受理。
  任意の幅 ≤t の元 donor flags の族、元径ラベル数 N、有向重量 D に対し
  `N + (g8StarSlope0203 t r / 2) * D ≤ Σ DP(flags,r)` を Lean で供給する。
  0245 の実 occupied cost 下界へこの予算を消費する最終結合は別。
  新しい自己完結バッチの原ログとSHAは Archives。
- `ThirdG9ActualOrdinaryOccupied0330` および
  `ThirdG9ActualOrdinaryOccupiedPay0330` は、普通単点受信先の元 D−1
  費用を同一 chart で全 r≥2 に供給する草稿。偶数 D（橋なし）も同一
  flags の純費用を利用する。条件・端点の紙面照合は CUTS.ja.md。
- 必要残余は、上記非平坦算術の完全な二相受理、元 Step B の現物ラベル
  幅・D/D−1重量のLean供給、同じ物理rawへの有限チャート pullback、
  G2 full normalized projection の実消費、weighted hzero、公式根への照合。
  特別受信先 t=4,5 の小幅は0245の t≥6 型に含まれない。CUTS.ja.mdに
  正確な小幅の料金・実星構成を書き分けた。新規無条件 GridSpan はない。

## 再開順
1. 根が公開して実リモートで確認した小区間から、未受理 affine run を続ける。
   `verify-restored-arithmetic.sh` は現在の一つの共有 guard と既定上限を
   使用し、小片ごとに source/object/strict/kernel/audit を即時封印する。
2. 未復元の元 chart 依存・旧 `ThirdG9BridgeCost` を揃え、`ThirdG9ActualNonFlatOccupied0245`
   と全rank receiver consumer を実行する。合格済み affine/partial/slope/mass は再走不要。
3. 既受理オブジェクトを replay せず、実 all-occupancy の型の一致、
   行・列の元ラベル配置、hPay と G2 join を実消費する。

全5件の実測合計: strict 14.654秒、別公理監査 5.396秒、独立 12.419秒。
共有 guard の待機時間と遠隔保存の時間はこの合計に含めない。
