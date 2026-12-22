# 長方形H3 継続 18:18 JST（中間固定）
基準 c9139146873cc2ae3295da409a9341cf9ad9b147。研究ブランチ research/rect-h3-global-lean-plan-20261219。第4版・統合稿・V24・原受理物不変更。H3Exact 全域は未完成、公式提出・PRなし。Lean4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit22秒、K17秒、単一ロック、MemAvailable4450000KiB床、許容公理 propext/Classical.choice/Quot.soundのみ。

## 実根の構造的軽量化とP37/P38
現行17:41閉包の唯一の直接 `import Lean` は復元代替 ThirdFiniteOverlapRecovered (7c5913b8…)。歴史的原ソース 3b80a4a256d79a183f13dc3f7964a47c52b0bbfba10342dc717c1d57b920ea87 は `import Lean.Elab.Tactic.Decide`。原ソース strict3.161s/1,098,160KiB、監査0.416s/764,652、K3.348s/952,932、propextのみ、original olean a97cc6bd2becd1409f83eddbdc83fdf50fd37f59a338eefe29dfe55a2a507c0a 完全一致。元消費側 6233b81d… は旧1920独立検証でもa97選択。実標準binary header 4,750件を捕捉し、old 4,750→new 3,903、追加0・除去847・frontier0。raw base74,330,152B/private466,518,352B/server5,984,048B、計546,832,552B削減（RSSと別）。原本不変更・別一名一選択。42566/42772/Odd5/G29圧縮の原値証明を再検査しない。HIGHER旧経路は67候補除去に67追加、純削減上限約3.2MBで後続未確定、Case3a 34除去27追加も小さいため停止。未参照123モジュールの一括削除なし。

P37: `RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 : H3Exact ↔ Ends scopeAfterG29D2425660203`。元ソース45e9d78c…、元olean7089968be3c051e523bacae9b8e50d726ee1a954fd5fe07739e58875fe99eb73完全一致。strict3.033s /3,301,468KiB、named audit2.246s/3,268,960、K3.058s/2,950,308。前回strict失敗3,611,884比310,416KiB低下。p37_second_remaining_0203 も同一原型・同時監査受理。
P38: `RectangularH3.Backwards107.official_after_g29_and_d2_both_0203 : H3Exact ↔ Ends scopeAfterG29D2Both0203`。元ソース01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2、obj27095ff062133fc02f82516dcf9de64c1f3fad2a3cb0c8358448297293e99ab3。strict2.710s/3,314,708KiB、audit2.231s/3,283,596、K4.115s/2,968,232。前回3,633,224比318,516KiB低下。真のP37+42772実証人消費。第2欠損層 (4,27,72;77) の公式除外と no_second_deficit_after_g29_and_d2_both_0203 を受理。公式切断1。

## 累積G9・CENTERED
`RectangularH3.Backwards107.official_after_p38_all_wide_g9_1818 : H3Exact ↔ Ends scopeAfterP38AllWideG91818`、実P38+偶奇混合3Validを正準afterHit_iffで実消費。新源56d61a0533f58b3890b16d5541eb072a54a6a4d824aaf6ec4277239a8a42ac04、obj c4a437de2cf1eccfc3a4fb18354f4b7883d863d1eef82e54be53af9bde08b56d。strict2.749s/3,383,880KiB、audit2.351s/3,352,940、K5.519s/3,036,244。祖先Cap維持。実point (14,117,155;894) はP38と偶奇の後の残存から混合で除外。混合実除外非空。三領域は同じ幅条件と元 roster 域、smallWide全域とはしない。公式切断3。

原CENTERED157 witness `RectangularH3.Centered.FloorRoster.NewBandPilot.exactGrid_25_76_157_band : GridSpan 25 76 157 (expected 25 76 157)` 元ソース8d17f705…、strict4.969s /2,853,532KiB、K5.422s/2,354,092。全52以前の不足はP38実閉包で供給済み。実全ルートimportでhelper重複したため、原先頭40行と既受理 CenteredPairedBandHelpers の字句一致を確認し原証明後半をそのまま既受理helper importから再受理。native src1c40dcd0556d2f2ebf125dbfccbef66f04bf188ba2c5807b3109b785948b5f61、obj a1033ba8c9971f49878d3aa45463893dacb94a6e4100ab45c3fc401d5e784045。strict4.475s/2,851,784、audit1.683s/2,565,960、K5.191s/2,353,684。両方3公理。G9後も真に残存する点を受理。

最新根 `RectangularH3.Backwards107.official_after_p38_wide_g9_centered157_1818 : H3Exact ↔ Ends scopeAfterP38WideG9Centered1571818` (source256141e46e871c189b920df72c81c1e8c0546c9be0cb4844c3baa7db435be0e4、obj32d9038d1197ffe170f2884547ca59a824b9c50d2461cfe99a49f4d06b1cf817)。CENTERED singleton valid と実累積根消費。strict2.949s/3,388,504KiB、audit2.600s/3,353,588、K5.217s/3,036,936。公式切断1。
新規切断は計5述語（D2固定1、偶/奇/混合広幅G9の3、CENTERED固定1）。いずれも真のScope・ancestor Capを維持。P37復元は追加切断に数えない。重複を除いた全残存点数は未算出。

空の実選択ディレクトリから新規再構成・検証: 6,647本体（研究2,742・標準3,905）と11,715付属ファイル全SHA一致、frontier0、旧classifier幅広いimportなし。先行最新根oleanを出力側に置かず、同じ原rootソースを新しい実選択でstrict2.315s/3,399,900KiB、audit2.150s/3,364,068、K2.714s/3,049,072。生成root SHA32d9038d…完全一致。FinalClosureアーカイブ・プロバイダマニフェスト・source/receipt保存。これは現在の同一機械上で空の選択ディレクトリを再構成した確認であり、別クラウドにおける全ツールチェーン新規ダウンロードまでの再現ではない。

## 残存
最新根でBAND(13,13,91;134)が依然 live。rank135のBAND95は消費済み。物理入力・共通packed no-carry証明・実kernel復元を継続。中央X.2全域は別の未証明義務で、CENTERED一点除外で閉じたとはしない。他の13葉の祖先除外を維持。
