# 長方形H3 Continuation-1854
研究ブランチ、基準 4a089ed2e4e676007084f98eb353ddb1a484755d。第4版・統合稿・既受理証拠を変更せず。公式提出・PRなし。

## 確定した公式除外：HIGHER広幅・平方根・無割引
```lean
RectangularH3.Backwards107.official_after_higher_wide_sqrt_1828 :
  H3Exact ↔ Ends scopeAfterHigherWideSqrt1828
```
`scopeAfterHigherWideSqrt1828 := afterHit scopeAfterA17FifthD9AndD71104 higherWideSqrtHit1828`。
Strict領域と現行のScope/Capのうち (350≤b, 2b<E, 4E<5L, L+2f<f²)（(f=E−L)）だけを除いた新しい公式根。旧D7・D9・A17切断を含む基底から無条件に合成。新しい公式除外はこの一領域、全HIGHERやH3全域は未完。
厳格5.964秒・3,063,708 KiB、独立8.945秒・2,723,408 KiB。許容3公理のみ。証明済み幾何側の定理を変えず、共通の推移importを増やしていた `Coverage` と `ThirdFiniteOverlapRecovered` の一括 `import Lean` を最小のomega/decideエントリへ絞った。両宣言本体の差分なし、各薄型overlayも厳格・独立受理。ヘッダ5,826→4,979、旧失敗時比ピーク425,572 KiB減。片方だけでは一括importが残ると事前静的監査で判明し、既知の失敗を再走していない。旧高欠損Validをこの新根のimportに同時投入していない。
ソースと原ログ: `Endpoints/Verified/OfficialAfterHigherWideSqrt1854.lean` と `.R2.{strict,kernel}.log`。厳密な依存ピン: `Endpoints/Replay/`。
BAND(13,13,95;135)、D8(13,38,375;437)、G29(25,47,75;608)は全て幅350未満。公式cutとは交差せず、現行証明を停止しない。

## 論文の較正
第14・15版本文とソースを取得して確認。詳細は `Audit/PAPER-LEAN.ja.md`。系6.60の行数限界によりD8・BANDの直接代用はできない。D8は紙面定理6.61・6.79で別存在証人の算術を満たす。BANDは定理6.88／付録Mの別構成（残20×20と20×10）を独立数値計算で再現した。G29は定理6.56を使う別の152周期構成が付録Hにあるが、現行8残差の証拠ではない。どの別経路も元接空間・共通配置・第三因子をLeanで検証してから採否。一般G9の現在のhzeroを直接与える紙面結果は未確認。第16版以降は今回本文を確認していない。

## 旧高欠損Case 3a：基底を分けた並行公式同値
`RectangularH3.Backwards107.official_high_after_d7_thin_surfaces_1854 : H3Exact ↔ Ends (afterHit scopeAfterA17FifthD9AndD71104 sharedSpineCase3aHighHit0848)`。厳格7.815秒／3,035,292 KiB、独立13.672秒／2,700,740 KiB、標準3公理。独立の初回は読込パス列挙で17秒タイムアウト、厳格を再走せず、採用されるオブジェクトが変わらないことをピンで確認してパス重複だけを除去し、独立再実行で受理。メモリ床・上限は変えていない。主ルートに同時に読ませておらず、HIGHERを含む新根の追加切断には数えない。ソースと原ログは `HighValid/Verified/`、別再開経路は `HighValid/Replay/`。

## BAND・D8縮約・G9
- BAND：実逆積6,000成分（今回+720）、全幅42行を保存、必要な対角以下は1,711/7,260で先頭58行を結合。今回、別に不要な上側720成分を実際に省略（累計960）。次は行58～59の列0～59、その後60行目。純strict82.140秒・K94.825秒。残5,549必要成分、現行パックで約7,320検査。既存 `grid_of_lower_rows1828` の全行入力は未供給、BAND公式cutなし。
- D8小：元の全幅33行を保存したまま、必要対角以下780/4,656（現行丸め920/4,992）、先頭39行。次は39行。D8大：先頭パネル行0～57、必要436/77,028（丸め464/78,400）。残る次行58。第2パネルは同じ実行列の係数を別推測で埋めず、実係数2,352/3,136を照合した（あと784）。同一canonical Uに行をつなぐ型とパネルのFin被覆、共有桁詰め `hw` を受理（`hw`3.468秒／4.228秒）。第2パネルの実逆積はまだ0。大小の単射性・無条件 `GridSpan 13 38 375 437`・公式除外は未達。
- G9：正階数の初期配置全体を、点を選ぶより先に固定した有限チャート族で覆い、変数数k(A+B−k)−1と原ピボットの可逆性を証明（4.793秒／5.142秒）。全評価点に共通に選んだ累積分母による局所経路の接続（3.815秒／3.983秒）と同一右残余ベクトル読戻し（4.407秒／5.008秒）も受理。残りは元順序の全悪ドナー経路に対する固定有限族の具体化、共有橋を一度だけ数えたG8全次元、元実G2のhzero。第三ギャップの無条件追加cutなし。

## D8：実腕入力の完全供給
```lean
RectangularH3.D8Arm1552.all_physical_arms1624 (m : Fin 57) : ArmValid1624 m
RectangularH3.D8Arm1552.grid_13_38_375_of_mixed1854
  (hBig : Function.Injective (galeReduced1422 L8 bigH1624).mulVec)
  (hSmall : Function.Injective (galeReduced1422 L2 smallH1624).mulVec) :
  GridSpan 13 38 375 437
```
前者は追加の仮定なしで全57実腕を供給する。後者は前者を元の消費定理へ実際に適用し、残るのが同一実配置のhBig/hSmallであることをLean型で確定した条件付き定理。前者 strict3.625／K4.090秒、後者strict2.829／K3.540秒、標準3公理。残り8腕、型付きの2区間、全称集約、消費定理の今回の純strict159.085／K173.953秒、共有待イベント和748.717秒、保持345.009秒。受理済み腕は再検証しない。D8の無条件GridSpanと最新公式根の切断はまだない。

## G29
1064時点正式受理。 `RectangularH3.Krylov.TemporalCompact01L.first_one_thousand_sixty_four_actual_joined` strict5.182秒／K7.422秒、`RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix1064_physical` strict5.064秒／K7.623秒、標準3公理。原ログ `G29/Next1064/log`。新規13件の純66.001秒／94.952秒、共有待828.481秒／保持162.189秒（イベント和）、ピーク3,307,068／2,852,496 KiB。010最初の非特異性まで残1,018観測、32窓（最後26時点）。全体34/38は変わらない。011の320/1,042空間行は既受理のまま、物理時系列とは別。付録Hの別有限検証が最短と確認できていないため、既定の8残差と `SmallExactTails` を維持する。

次の1096窓は.300秒でソース生成のみ、Lean未実行。 `G29/Next1096/GENERATED-SHA256` は `6d392b75d479ab80fec9ba52c0b28bbac5f526528ad9ba1950d8ef6983f8d0ba`。再開は `G29C1096Words0`。
