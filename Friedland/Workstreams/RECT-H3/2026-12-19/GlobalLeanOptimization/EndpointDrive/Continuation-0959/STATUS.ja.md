# 長方形H3：09:59 指示からの継続

基準 `f4f947b24f51c7b5c1c436e8b62f2686cd81392a`。第4版・統合稿・既合格成果を固定し、gpt-6.2-astra / ultra 6体で分担。許容は標準3公理のみ。公式提出なし。

## SHARED_SPINE の全高欠損と、最新根

凍結した `valid_case3a_high_split_minimum_0925` を **DirectFour 後**の根で実消費した。
```lean
RectangularH3.Backwards107.official_high_after_direct_four_0959 :
  H3Exact ↔ Ends (afterHit scopeAfterDirectFourBeforeAllFour0959 sharedSpineCase3aHighHit0848)
```
直接importは既合格DirectFour根と凍結Validの2つ。厳格8.744秒／独立4.430秒／公理監査2.674秒、実測最大RSS3,443,988 KiB（工程を合わせたピーク）。静的ファイル別差分は Wide→Direct +22件/6,161,256 B、Direct→All +37件/11,802,144 B、すべて通常 .olean、Mathlib・IR・private追加なし。入力相対パス、バイト数、SHA-256を `Replay/HighClosureCensus/FILE_DELTA.tsv` に記録した。

最小の次の実消費を試した。AllFourを入れず、a=5, b≥29 のrank-Fourだけを `ThirdFiveGridAssembly103` と `ThirdCanonicalActualPacketWidth103` から追加（+9件/2.190 MiB）。通常 -M3350 のインタープリターでメモリ例外（RSS3,431,752 KiB）、独立未実施。この差分を検証済み範囲としない。次の大きな箇所は `ThirdFiveActualCapacity103`（747,488 B）、`ThirdActualWidthCompletion103`（443,600 B）。既存事実・同じ体・標準公理を変えていない。新しいA17・整数セクターを保持した最新根に全高欠損を統合したわけではなく、最新根の高欠損除外は依然として整数条件付き。

## 最新根で新たに閉じた範囲

```lean
RectangularH3.Backwards107.official_after_third_wing_a17_third_0959 :
  H3Exact ↔ Ends scopeAfterThirdWingA17Third0959
```
A17第二群、小欠損整数・D2・高欠損整数余裕等を保持し、(17,39,57;341),(17,50,68;435),(17,51,69;444) を実割当から無条件GridSpan・旧Scope・Capまで確認して切断。幾何は厳格15.013秒／独立13.352秒。公式合成は4.664秒／4.044秒。最高3,357,808 KiB。標準3公理のみ。これは全高欠損を挿入した根ではない。

## 何が整数条件の外に残るか

正の (f=E-L)、(13≤a, 2E≤3b) の下で、整数余裕の成立は
`c ≤ (R*(L/f))/(L/f+1)` と同値。失敗範囲は `(R*(L/f))/(L/f+1) < c ≤ R*L/E`。厳格2.634秒、独立3.326秒、監査2.172秒。元の算術と `AxisGraph.integral_iff` を消費し、幾何未証明域の境界だけを特定した。

`case3a_f789_live_after_a17_third_0959`：以前証明した実Scope+Capをそのまま転送し、(13,36,360), (13,38,375), (13,40,391) がA17第三群を追加した **最新根でも** 生きた端点であることを厳格2.681秒、独立3.692秒、監査2.676秒で確認。これらのGridSpanではない。f=2奇数末端の補集合には古い幾何の最小入力を復元中。

## HIGHER / FIVECORE

`higher_raw_all_pairs_same_point0941` の厳格2.139秒／独立2.789秒、`higher_actual_retained_record_charge0959` の厳格9.568秒／独立3.676秒を確認。元の同じ座標の全ラベル対に非零guardを揃え、同じZの実保持記録で共有1セルを重複生成せず数える。実欠損族上の支配性、真の可動Zの微分、動く旗を含めたファイバー次元は別の未供給入力。無条件GridSpanではない。

## G29 / BAND

G29の固定328、第一左非特異性の末尾一致からの条件付き証明、34/38は固定。328→360を連続更新で検査しており、枝の部分合格は同時物理一致に数えない。BANDも既合格のA行11、条件付き搬送、保存核は再証明せず、物理行10とリテラル窓の未照合に限定した。

BAND保存時点：窓0物理A行10の列0–26、窓1の実スライス3と4の行11全34係数が合格。スライス3の全列定理も厳格2.515秒／独立2.922秒。スライス4全列consumerと行10列27–29はこの保存時点に含まない。実A全体 hA、ペア行列上の核完全性 hPair、実スライスの核復元 hK が不足するため、無条件搬送は未完成。保存済み核と左下135成分は再検証していない。

奇数D2の復元は54モジュールに絞り、16既合格をそのまま再使用。復元用アーカイブの29/38は10:10:45の原ログ境界であり、元の116モジュールや古い -M4600 の全再走を意味しない。

G29の窓328→360は22/22合格。実行列・境界・Padéを同時に結ぶ packed_prefix360_physical まで閉じた。-M3350、厳格122.576秒／独立93.840秒、共有ロックの重複を除く待機470.818秒／保持225.504秒。待機は同時作業を含む観測で、再試行なし（全8短グループ exit 0）。第一縮約行列の条件付き非特異性を無条件化するための残りは実モーメント1,722時点（32刻み54窓）。残り7行列と共有穴・元物理接行列も未完。従ってG29は34/38のままで、新規公式除外には数えない。密PLU・旧右バンクの一律再走・時点別の独立冪展開は継続停止。

## 今回の最新根：Case 3a の f=2 残余を除外

固定していた整数余裕成立域に、元証明の実奇数配置を追加して合成。
```lean
RectangularH3.Backwards107.case3a_two_full_grid_1000
  {a b c : ℕ} (hs : Strict a b c) (ha : 13 ≤ a)
  (hf : deficit a b c = L a b + 2) (hh : 2 * deficit a b c ≤ 3 * b) :
  GridSpan a b c (expected a b c)

RectangularH3.Backwards107.official_after_a17_third_and_case3a_two_odd_1000 :
  H3Exact ↔ Ends (afterHit scopeAfterThirdWingA17Third0959
    sharedSpineCase3aTwoOddResidualHit1000)
```
後者はA17第三群、A17第二群、f=2とf=3～9の整数余裕、高欠損の整数余裕を保持。新たに除外するのはこの最新根上の、13≤a・f=2・2E≤3b・既存D2整数条件不成立の全残余。実例 GridSpan 13 28 307 323 も合格。幾何は厳格3.496秒／独立3.301秒。公式consumerは厳格3.294秒／独立4.664秒、ピーク3,354,680／2,941,340 KiB。標準3公理のみ。f=2の個別検査は終了。f=3～9の整数外と、高欠損全域の最新根合成はまだ残る。
