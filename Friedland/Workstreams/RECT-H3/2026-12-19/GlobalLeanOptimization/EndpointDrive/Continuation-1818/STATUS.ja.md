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

## G9の5切断の実際の非空性と共通算術
`even_g9_point_native_p38_1818` (13,101,117;671), `odd_g9_point_native_p38_1818` (13,130,151;874) は実P38及び偶cut後のScope/CapとそれぞれHitが成立。d1d2465c…→989aa562… strict4.260s/3,441,128KiB, K2.894s/3,048,996KiB。混合 `mixed_g9_actual_p38_intersection1818` (14,117,155;894) は実P38→偶→奇cut後も残存し混合で除外、strict2.862s/3,388,588KiB、K5.014s/3,037,384KiB。CENTERED157は三切断後live、D2はP37残存分類からlive。5切断すべて直前の残域非空を実証した。全除外点数は未算出。
`g9_wide_budget_union_exact1818` の共通 v は全full donors、偶要求／奇要求+偶u／奇要求+奇uの三枝が同一wide budgetを厳密に分割。odd demandのu≥3 とeven u≥4、mixed v−1 availability は元幅条件下で供給。t<6や狭幅枝に一般化しない。 
`g9_wide_budget_native_scope_exact1818 {a b c} (hs : Strict a b c) : scopeAfterP38WideG9Centered1571818 a b c ↔ scopeAfterG29D2Both0203 a b c ∧ Cap scopeAfterG29D2Both0203 a b c ∧ ¬thirdG9WideBudget1818 a b c ∧ ¬centered157Hit1818 a b c` strict2.621s/3,396,244KiB、K3.248s/3,047,456。最新CapはEndsに必要なので消さない。正準13葉の差分は Audit/RESIDUAL-13-LATEST.ja.md。
## X.2同一raw
`RectangularH3.X2.x2_original77_common_guard1818` の実証明受理。原(77)のm・支持・交差寸法・W/W′/WC・star・原eZなどの明示仮定の下で、同一 ambient x, 原y, 全ownerの補償 v, 選択e/SY, 原ラベル/未使用点保持、g,p標識と同じPnextを持つ `cotypeNativeGuard1444` の一つのtを構成する。源1b9a02f7e523347ca7b04723cb811b9261b3aa3c12548ae0d1799297d53a8a6b、obj b00b6ca509b3f1b0a6f1bb5274cfa589744d6d9294999a36450632e57f2c6466。strict8.941s/3,195,108KiB、audit6.658s/3,127,420、初回K17.009s exit124。固定6213 providerのSHA・同一exact source/objectを検証した1回限りK-only再生16.013s/2,743,376KiB exit0、3公理。strict/auditとK-only再生のcombined receiptは独立封印、初回失敗を隠さない。Guard非空の実証明であって `Generic Guard` ではない。同じ原originの多項式評価とPnextのrank-openでのker一致、principal openと各H₀/実Hall rank witness、同一M,d,Lのh0/hRead、GridSpanが残る。
式(54) `short_physical_secant_row1741` same P/Q A,B/次所有者補償 strict4.219s/3,142,568KiB、K6.670s/2,709,884、3公理。局所物理式を実読戻し、全Hallを仮定のまま閉鎖としない。
## BAND91実共有算術
`Band91AfterWideG9Centered1818` で同じ(13,13,91;134)が最新Scope・Capに実残存、独立5.861s/3,038,916KiB。初期3腕各24×35: raw x/y readback + packed no-carry normalizationを同じNのもとでStrict/K。各 native kernel theorem `arm0_kernel_reconstruct1818` `arm1_kernel_reconstruct1818` `arm2_kernel_reconstruct1818` は `(x : Fin 35 → ZMod 1009) → Matrix.mulVec arm_iPhysicalMatrix x = 0 → nArm_i.mulVec (fun f => x (arm_iIndex (.inr f))) = x` の片方向実核復元。0 strict2.344/K2.300、1 strict2.266/K2.823、2 strict1.945/K2.542。個別成分の大規模列挙でなく各実行をcarry-safe整数で検証。
対134×169: `pair_all_target_relations1818` は134の正規化packed関係を全て実受理。pilot row0 strict3.013/K3.321、24行block strict4.801/K5.340。pivot/free RHSを一般式 `targetPairNat1818` で定義し、independent exact structural pivot/free proof受理。生の独立Field元座標x/yからpairWordを積因数分解し、実物理readbackを26座標/行（一行169係数）に縮約。全literal word equalityと実physical word equalityは区別。 
`band_step_onesided1818` と `band_terminal_onesided1818` strict2.329s/2,644,328KiB、audit2.029s/2,615,260、K2.421s/2,309,644。片方向の既受理kernel_reconstruct_of_normalized_table1200を用い、実零入力のactive row mapとretired-zero implicationを同時に次窓へ移す。終端Fin0。各窓の逆AN/核同型は要求しない。固定seed1 lag0の42窓は4独立ブロック（11+11+11+9窓）、外部出力 744KiB を固定SHA封印。ゼロ終端は外部計算段階であり、実Lean各窓・同一原座標への接続を消費しない限りGridSpanではない。全42窓の物理証明は残る。

対の全行受理: 134/134 raw physical words（各26物理座標の検査から169係数）、134/134 cached literal word equalities、134/134 packed normalized output row equations（各169係数）を共有健全性定理で検証。旧22646個別積の代わりに固定長carry-safe packを使用。 `RectangularH3.LowDeficit.BAND.pair_normalized_exact1818` は実 raw pair 134×169 の正規化積の全22,646係数を与える。さらに
```lean
theorem pair_kernel_reconstruct1818 (x : Fin 169 → ZMod 1009)
    (hx : Matrix.mulVec pairPhysicalMatrix1818 x = 0) :
    pairNMatrix1818.mulVec (fun f => x (pairNormIndex1818 (.inr f))) = x
```
strict2.603s/2,655,632KiB、audit1.755s/2,619,860、K2.474s/2,316,840、標準3公理。src b3bcebc65b9e4ea97e10e1985d7e9496fa913056d6508a1e9493de91d7754786、obj072e61b0efe1aad49704adf08481d2830e77a51bff0de50fd2ebfa1a9e1e370f、strict log5779211ffe311ffe4d33b7e0e201ac709158eab3f6c15bfa63be1c848afb7cd8、K log6b8cd47e7608e8b8780366182557c34755f571d3c2d15ee7cad8b6e5203cbf4f。3初期腕も実核復元完全受理。これは42窓の開始入力であり、逆ANや全体GridSpanとは異なる。lag0の実coordZ支持が4ブロック境界24/48/72を越えないこともLean受理。4終端の数値だけでは公式cutにならない。

`RectangularH3.LowDeficit.BAND.band91_pair_slice_read1818` は同じraw91seed1の転置接行列零ベクトルについて、全91スライスの共通35座標を実構成・元座標へ読戻す。 `band91_initial_three_state1818 (u : TensorIndex 13 13 91 → ZMod 1009) (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0) : Nonempty (Band91InitialThreeState1818 u)` は実t=0,1,2での腕を消費し、同じu,zから3×Fin11のactive初期自由座標を構成。strict2.263s/2,655,648KiB、監査1.698s/2,625,084、K2.771s/2,319,632。許容3公理。固定raw証人の第一窓への実接続が開始済み。以後各窓 actual C の積/zero/read/carry/終端を供給することが残る。

## 第一窓の実carry（最終到達）
- 実donor A24×35全係数、実weighted V35×33全係数、実C24×33全792係数の積関係 window0_allCPhysical1818 : win0DonorMatrix1818 * window0VPhysical1818 = win0CLiteral1818 を受理。strict2.495s/2,651,364KiB、監査1.962s/2,620,052、K2.469s/2,318,820。物理Cの正規化rank24、自由次元9の片方向復元 window0_kernel_reconstruct1818 も受理。
- 真のuの転置接行列零と同じ初期3状態sから band91_window0_C_zero1818 を供給、strict3.366s/2,654,544、K2.832s/2,322,112。外部数値の零を仮定しない。
- 最終の第一実窓:
```lean
RectangularH3.LowDeficit.BAND.band91_window0_actual_carry1818
  (u : TensorIndex 13 13 91 → ZMod 1009)
  (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY
    raw91seed1.coordZ)ᵀ).mulVec u = 0)
  (s : Band91InitialThreeState1818 u) :
  bandCarry1818 s.z 2 3 window0PostReader1818
```
実9自由座標を構成し、active slice 2だけを次窓に残し、零なら退役0,1も含む最初の3sliceが零になる。strict2.281秒/2,661,672KiB、監査2.065秒/2,628,244、K2.838秒/2,322,368、3公理。source232bc78a6a13210f633d433210bb8ca1ba6e637b0e7632920ff3010cb272e1ee、obj eb97c97f0969ac51c2b488334915c644a331f0f73e56195a18aeec8ce86020cd。これで真の第一窓1/42実carry完遂。41窓・4ブロックの終端・全原接行列零・標数0移送・GridSpan・公式singleton cut は残存。BAND91は公式除外済みではない。

## 最終検証計測
Dispatcher acceptedイベント167（うち同一最新root空選択再生1）、封印166 distinct、strict-only初回から同一object K-only再試験により合成受理の中央1件は別封印。未受理61（型・lint、時間、メモリを区別するOperations/ATTEMPT-KINDS.tsv）、未起動0。純strict成功和451.546s、audit337.448s、K608.720s、guard保持イベント和1866.528s、事前待機47.899s（和を壁時計にしない）。最終証明率ではない。第4版・統合稿・V24・原受理物不変更、公式提出なし。
