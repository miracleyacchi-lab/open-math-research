# 長方形H3 継続 2026-12-22 17:41 JST
基準 78cf0712010b39de85dc32481346a635acb6127f。研究ブランチ research/rect-h3-global-lean-plan-20261219。第4版・統合稿・V24と既受理原本不変更。公式提出・PRなし。Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit22秒、K17秒、単一ロック、MemAvailable4450000KiB床、許容3公理を維持。

## 新しい無条件領域と実残存性
`RectangularH3.ThirdG9.g9_mixed_native_grid1616` の全引数:
```lean
theorem g9_mixed_native_grid1616 {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+(v+1)*t) (hc : c=u+1+(v+1))
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2)
    (ha : 2*t+1≤a) (hab : a≤b) (hbc : b<c) (htR : t≤R)
    (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hOdd : ((t-1)*(L-t))%2=1) (hu : u%2=1) (hu3 : 3≤u) :
    GridSpan a b c R
```
実ラベル、通常・混合受信先、同じ特殊ドナーの保護と両軸実局所階数を直接供給して受理。Strict11.446秒/3,360,368KiB、named audit4.603秒/3,218,196KiB、独立12.113秒/2,833,608KiB。source c2ccee78491bdcae21605145c87ff6b10f8daf8f9df215dc986191d3a6f8178f、object a9fff0c3d362934ec6461494e7b72a46207671a907c0e2674039075ea5c28006。
`RectangularH3.Backwards107.valid_third_g9_mixed1702 : ∀ {a b c}, Strict a b c → thirdG9MixedHit1702 a b c → GridSpan a b c (expected a b c)` 受理。Strict4.605秒/2,768,824KiB、K9.714秒/2,438,712KiB、許容3公理。Hitの全算術条件は Verified/G9/ThirdG9MixedValid1702.lean の定義どおり（広幅条件を勝手に削らない）。
`third_g9_mixed_hit_14_117_155_1741` 検証済み。さらに原P37上の同一点 Strict∧Scope∧Cap は `mixed_g9_point_p37_live1741` で独立K-only再生4.338秒/3,346,536KiB。expected=894。したがって実残存域との交差は非空。混合G9のこの領域は無条件のGridSpanだが、最新累積公式根は未接続。公式除外増分0。
## P37/P38実閉包
実P37凍結 `RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 : H3Exact ↔ Ends scopeAfterG29D2425660203`。旧strict 8.351秒/3,323,404KiB、旧K9.236秒/2,878,240KiBの原票を保持。現在の選択には旧バイトがないため正規再構成されたものも含まれる。旧7089968be3c051e523bacae9b8e50d726ee1a954fd5fe07739e58875fe99eb73 は現在の非圧縮真の閉包で前回K-only4.299秒/3,354,860KiB。現行新圧縮閉包でも旧根の実独立K-only4.212秒/3,321,732KiB。初回K-onlyのsymlink走査失敗は別記。
- 実宣言監査: 2,269研究モジュール、45,933宣言レコード、45,816 distinct、実到達40,805レコード/2,146研究モジュール。123モジュールの宣言は根の証明項から参照されない（約29.932MiB）。全部の除去には205モジュールの再構成と、未使用宣言75件の追加整理が必要と試算。未参照=即import削除ではない。
- 42566: 9圧縮部品、2,533件の旧RHSと新RHSの定義同値を全件Strict/Kで証明、原実GridSpanの再構成、正準GF5ShardF42566Gridの実消費も合格。raw60,626,344→10,357,256 B＋共通codec142,600 B（50,126,488B削減）。Odd5 474件の定義同値+物理チェック+GridSpanの実消費が受理（9,540,696B削減）。
- G29: 25組の元実リテラルを固定幅整数テープ化し、全リストの原RHS等式と元の literalFillOK を実受理。25部品55,305,856→333,256B＋codec35,712B。実正準 CyclicLiteralReceiver90134 も圧縮入力で再受理。原G29の数学を変更しない。
- P37実原ソース 45e9d78c411fcb7202966d190d740a3907c123f4da140155e21d0369890e8ec5。圧縮変更40実objectを一名一選択し閉包2,424。変更分127,320,608→12,716,176B、114,604,432B削減（109.3MiB）。Strict2.643秒 peak3,611,884KiB exit134 interpreter memory exception、前回3,644,636KiBより32,752KiB低下。現在strict受理なし。K-onlyは上記、同じ旧object+新変更入力全一致。薄型点証明シムを含めない。
- 42772: 11圧縮部品と2,653個のRHS実一致を全件受理、実正準ソース f63e6fd73ca44745bdeea20d81ee68d524e36ca1336a5ffabe665f9835fd3db0 を9実条件で再受理、同じobject SHA ffaf01477828a3f954206fe59ca77a85eade53b77df117e58342c23fea3670d1。Strict2.658秒/2,580,844KiB、audit2.471秒/2,560,176、K4.211秒/2,260,552、3公理。raw70,503,680→11,087,520B、追加codec40,048B（既42566 codec共用、59,376,112B追加削減）。
- P38実原ソース 01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2、実旧P37+新K-only整合・42772正準証人・一名一選択2,574件。未供給データなしでStrict2.380秒 peak3,633,224KiB exit134 interpreter memory exception。前回3,676,020KiBより42,796KiB低下。oleanなし、独立K/公理監査は未実施。公式P38および偶/奇/混合G9の実公式切断未成立。P37が現行の歴史的公式根。
- 原来の狭い実依存への復元監査: 旧部分表1,558名、現2,420名、共通1,511（1,510 SHA同一、HigherWideSqrtScope1828のみ差）。177 relink行は旧pin既知差56と旧pin未確認121。差分909名が全部不要とはいえない。旧HIGHER最初の未回収10件の原ソースは10/10あるが旧object0/10。現alternate318、旧known277＋未解明10。旧経路に置き換えれば最大69名/26.554MiB旧knownにない項目が候補で、同時に新規47旧knownと未解明輸入が必要。実純削減未確定。旧D8 K-only standard 2,424個のbase/private/serverサイズ比較ではbase差88B一件のみ（SHA一致とは別）。A17分岐のpruned試験は3,432,528KiBでOOM、今回圧縮object0件到達なので同一再試験停止。全24候補9,217,520Bは静的な上限で効果未確認。標準module化は legacy 直接import禁止、Lean公開replayは全定義/証明をカーネル検査しても全依存の移行と公理監査が必要。メタデータ読込だけを公式証明に使わない。
## 中央とBAND
中央X.2: 同一rawの全所有者構成 `x2_cotype_fixed_common_seed1616`、元(77)の全所有者・補償付き実y・交差・WCの次元/rank保存 `x2_cotype_original_77_retained1521`、固定元標識第三バンク `cotype_original_third_seed1702`、short物理接列、secondary/primary読戻し、補償、実x表 `short_original_first_axis1741` 等が受理。残るは同一Aの W/W′/WC基底、OC/EC/e、第二軸ピボット、傾き、同一共通guard非空、全Hall、同じ M,d,L の h0/hRead。GridSpan未証明。
CENTERED(25,76,157;1166)とBAND(13,13,91;134) は原P37の実Strict∧Scope∧Capを独立K-onlyで証明（4.926秒/3,346,600KiBおよび4.530秒/3,347,496KiB）。既受理BAND pilot95のrank135とは異なり134。同じprime1009 seed1 lag0 でBAND91の42窓・終端ゼロは外部計算。Leanでは対・全初期slice・初窓元腕の物理定義と対積1成分、元腕2成分を受理。残る正規化積（対22,646、三腕各840、初窓792）、完全性・carry、終端と標数0への接続。GridSpan/公式除外なし。最新13葉すべて閉じたとはしない。
## 運用/再開
取得済み検証物は3件以下の封印、ハッシュ索引 METRICS.tsv、CHECKPOINTS.tsv。174 dispatch pairedうち3点証明専用隔離シム（公式同名rootとして使用禁止）を通常集計から除外、171 sealed paired。29不受理、10未起動。純strict成功和415.566秒、named audit170.842、K652.712、ロック保持イベント和1534.206秒、guard待機52.967秒（壁時計とは別）。新たな公式除外なし、H3Exact未完。
次: old HIGHER/Case3a/SIX_ONE実厳格の選択元をハッシュ・型・実ヘッダで復元し、現177 relink赤字のうち実閉包を縮める根だけ変更。旧行/新圧縮RHSは再検査不要。同一失敗経路を再投入しない。P38→偶/奇/混合G9のValidを正準の定義で実消費するまで公式除外0。公式根のstrict/K/audit復旧を優先。中央の実基底と全Hall/h0/hRead、BAND91の必要積/窓を並行し、他の13葉も正規Scope/Capで確認する。仕上げ資料: OfficialReplay/*、Audit/*、Operations/Resume/*。
