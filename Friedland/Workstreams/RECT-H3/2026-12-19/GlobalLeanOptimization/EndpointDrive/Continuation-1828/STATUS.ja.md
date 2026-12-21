# 長方形H3：Continuation-1828
基準 2f592d8516fc5132731577d4e9c3d49b14b10896。第4版・統合稿・既受理成果・上限を変更せず。研究ブランチのみ。公式提出・PRなし。
公式根：`RectangularH3.Backwards107.official_after_a17_fifth_d9_and_d7_1104 : H3Exact ↔ Ends scopeAfterA17FifthD9AndD71104`。

## 三角条件をBANDとD8に適用
`RectangularH3.mulVec_injective_of_unit_upper_product1828` は有限添字上の `U * R` について、任意の `key : I → Nat` と `∀ i j, key j ≤ key i → (U * R) i j = if i = j then 1 else 0` から `Function.Injective R.mulVec` を得る。1.378秒／2.301秒（順に厳格／独立カーネル）。上三角側を任意のまま残し、検査回避分を受理済みに数えない。
BAND：同じ `U1624`・`donorReduced1522 L H pi eta` に限定した `RectangularH3.BandCoordinate1522.grid_of_lower_rows1828 (h : ∀ r, RectangularH3.BandCoordinate.Mixed1522.rowLowerChecked1828 r) : GridSpan 13 13 95 135` は3.002／3.338秒、標準3公理。条件付きであって、全行のhは未供給。
実係数は5,280成分（+840）、全列42行、対角以下46行。行42〜45では後半60列×4=240を実際に省略。同じ6マーク運用で行42〜59の全1,080成分を省略する計画を採用済み。実際の対角以下受理は1,081/7,260、残り6,179。固定粗バッチでは残る検査8,040。次：行46〜47の列0〜59。実係数検証は純81.120／89.633秒。

D8：`RectangularH3.D8Coordinate.Small1552.smallGale_injective_of_lower_cells1828`、`RectangularH3.D8Coordinate.Large1624.largeGale_injective_of_lower_cells1828` は同じ物理 `L/H/pi/eta` から最終 `galeReduced1422 L H` の単射性に供給する条件付き定理。2.380／3.080秒、標準3公理。小は全列受理33行のまま、行33〜36は前半5マークのみに切り詰め、追加実積160成分（うち必要142）、全96列×4に比べ224検査を実際に省略。対角以下は先頭37行、必要703・パック丸め840の各成分を保持。次は行37。
大は `j=8*t+k`、必要な行 `i≥8*t` だけにすれば8列パネルで153,664から78,400成分になる。一般Fin被覆モジュールの修正版は未受理、第二パネル未着手。固定第一パネルは行0〜53まで（丸め432、必要404）、旧パネル外24を含む既受理物理成分456。次は行54。旧上側で既受理のセルは凍結する。hSmall/hBigはともに未供給。

## D8実腕
49/57（+7、元375〜382と0〜40）、先頭44腕を型付けして結合済み。次は位置49・元ラベル41、生成済み未検証。22件の厳格122.699秒／独立121.574秒、共有ロック待645.107・保持255.116秒はいずれもイベント和、生成1.914秒。あるグループの時間切れ後に未受理Doneだけを再開。残り8腕と全称hArmの合成、独立したhBig/hSmallの証人が必要。

## 第三ギャップG9
`RectangularH3.ThirdG9.g7_actual_paired_path_input` 3.433／3.808秒ほか6件。任意一つの実際の元ロスターについて、左右の旧中心・残余座標ピボットを全prefixで一つの分母にまとめ、原座標を読み戻す。全悪配置を覆う固定有限族、共有橋を一度だけ計上したG8全次元、元G2行列のhzeroは未供給。詳しい型とログはG9/README.ja.md。

## HIGHER：新しい無条件の領域定理
```lean
RectangularH3.LowDeficit.higher_actual_wide_sqrt_grid1759
    {a b c : ℕ} (hs : Strict a b c) (hb : 350 ≤ b)
    (hE : 2*b < deficit a b c) (hQ : 4*deficit a b c < 5*L a b)
    (hGap : let f : ℚ := (deficit a b c - L a b : ℕ);
      (L a b : ℚ) < f^2-2*f) :
    GridSpan a b c (expected a b c)
```
広幅・平方根・無割引の領域仮定のみ。物理配置のrawOpen、接触、最大点、小行列の供給は結論に幾何学的仮定として残らない。厳格3.264秒・RSS3,328,264 KiB、独立5.135秒・RSS2,901,820 KiB、許容3公理。正式ソース `Higher/Verified/HigherActualWideSqrtGridNarrow1828Light1828.lean`、原ログ `Higher/Verified/HigherActualWideSqrtGridNarrow1828Light1828.R4.{strict,kernel}.log`。高欠損Case 3a全体や他のHIGHER枝と同一ではない。
旧rawOpen＋Formula4の実合成はinterpreter例外（3,671,344 KiB、2.775秒）で独立未実施。必要だったomega/abel以外の一括importを切り離し、別名の必要な下流モジュールを凍結済み旧オブジェクトと別に検証。rawOpen Strictピーク3,420,544→2,832,444 KiB。実t=0合成は3.775秒／5.554秒 (Strictピーク3,334,492 KiB)。上限引上げや追加公理なし。正規化した広幅算術を実接触の出口に実消費した。

## G29
1032正式受理。`RectangularH3.Krylov.TemporalCompact01L.first_one_thousand_thirty_two_actual_joined` 厳格3.697／独立6.335秒、`RectangularH3.Krylov.Small01LeftPolyTapes.packed_prefix1032_physical` 厳格3.360／独立6.238秒、ともに標準3公理。`G29/Next1032/log/` に元記録。新規13モジュールの純54.790／82.409秒、ピーク3,304,832／2,851,156 KiB、共有ロック待814.600秒、保持138.232秒。010の初回detまで1,050観測（33窓、最後26）、全体34/38。無条件の第一detは未達。
011の既受理は空間行0–319で、残る空間列係数の行は320–1041（722）。時点の物理一致は別で、受理済みPrefixは未発見。アーカイブは `G29/011-PINS.tsv` と `G29/REMAINING-011.md` で確認。8縮約すべての疎性は確認したが単項行・列なし。010/011の32段の限定診断だけでは速い全消去の根拠にならないため、新消去検証器は作らず現行決定論的経路を維持した。

## 最新公式根への接続の判定
`RectangularH3.Backwards107.higher_wide_sqrt_hit_grid1828 {a b c : ℕ} (hs : Strict a b c) (hh : higherWideSqrtHit1828 a b c) : GridSpan a b c (expected a b c)` は厳格3.684秒／独立5.444秒、標準3公理で受理。HitはNatで b≥350、2b<E、4E<5L、L+2f<f²（f=E−L）。
実際の最新D7根への合成 `OfficialAfterHigherWideSqrt1828` は、完全な既受理LEAN_PATHにて通常 -M3350 で実行したが、5.265秒・ピーク3,489,280 KiBのinterpreterメモリ例外。独立検証未実施。これは数学的な追加仮定を検出したものではない。証明済みの領域と公式根からの除外を分離する。今回の新規公式除外は0。現行公式根は更新していない。

再開用G29の1064は生成のみ（0.191秒）。`G29/Next1064/GENERATED-SHA256` のSHA-256は `ab88a82bd7b256570c04e071866ee307cba28b39ddfb4f1f86c8697179e52ebb`。次回は `G29C1064Words0` から、1032受理を再走しない。
