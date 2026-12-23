# a=4 担当E（1059継続）
基準P44: scopeAfterGeneralFirstExcessShort1015。P45第一欠損全域とP46 balanced、P47以後の追加cutは親管理。a4の第一欠損の追加作業なし。原本、旧受理、BAND91は未変更・再検証なし。旧FourPeriodObstruction-r2 OOM経路は再試行せず、ScopeOnly実cutからの軽量消費で新規証明した。

## 受理された数学
- FourUniformPeriod1059-r1/FourUniformPeriod1059.lean:
  RectangularH3.Backwards107.four_p44_uniform_period_deficit1059 {b c s : ℕ}
    (hp : scopeAfterGeneralFirstExcessShort1015 4 b c)
    (htop : c=smallRankHigh0225 4 b (expected 4 b c))
    (he : deficit 4 b c=L 4 b+s) (hs3 : 3≤s) (hh : 2*s≤L 4 b) :
    (expected 4 b c-c)*(deficit 4 b c/s)<expected 4 b c.
  実cut list index48 remainderActualHit2258否定と整数算術だけを消費。P44後継祖先にも適用可能。R−c個の独立一行periodが各floor(E/s)印しか運べないため同一一行周期経路では全Rを被覆できない。幾何不成立・GridSpan失敗を意味しない。object e293a2786884331a8d5feb18930f677ea9a71ee2dab9d8de073bb3b587a3de20。
- B9LocalBudget1059-r1/B9LocalBudget1059.lean: four_grouped_receiver_need1059、元のGroupedBudget0411から実2合法源のみの受信先局所式（source row mass, packet幅、slot費用、delivery）へ厳密縮約。object 1f8018f481986cb570a2921d4a2c2fb24b417a6150ca08ca78bf5f7604126334。
- B9BudgetCheck-r2/B9BudgetCheck1059.lean: b9_budget_of_actual1059、上の必要条件をFin10の有限tapeに落とす。object 4530a9c2462fa144083755697eb11d1716a24a3242a83ffe926a10afa283b3ca。
- Geometry-r2/FourBlockRadial1059.lean: RectangularH3.Four.Multirow.radial_reconstruct1059 (F : Fin 3→Fin 4→ℂ) (h : radial1059 F) : 12係数中7係数の5自由座標への正確な等式（全成分と正符号はソース参照）。object 875cbb4c0885b7776e83316c010fd89b3ea9181ac84bb7629cdf6283126f8197。
- Geometry-r2/FourMaskedGale1059.lean: generic_gale_masked1059 + generic_embedding1059。y支持maskを多項式に先に適用、実mask条件を保つGeneric、同一raw変数へのinjective renameを証明。object dadc577f0d53bcadf9be498a607f267eefcde3ed1c211ab5f8f03d562257f30b。

## 真残存の確認
既受理four_p42_small_top1015よりb<10の真rank-top候補は(4,9,15;21),(4,9,17;22)のみ。s=4,3。両候補についてP44/P45以降の全cut否定を未受理。Group gateの有限必要条件に対して外部算術検査（local.py、local_relaxed.py、group.py）で合法候補M=0件だがLean否定は未完成。Fin10^4全体のkernel decide試行はOOM（ログ保存）、同じ方式再走禁止。m3を和から決定（B9BudgetTuple1059）で10×10小領域へ圧縮案を作成。c15は幅1/2・2幅classの総容量10<11による直接証明 B9NoGrouped151059 も用意。実Scope証明は幾何GridSpanと区別。

## 新しい多行Gale実幾何（c=15候補）
固定(4,9,15;21)を3物理bブロック（各3幅）に分け、各7 native marks。3 period×7 labelsのC triple（owner q）、A pair（q+1）、B pair（q+2）。Γ2行ずつ計6行、C係数(1,1),(1,-1),(1,2)、A/B同一(1,0),(0,1)。各物理ブロックは各他periodで5 foreign、同periodの2組は2 foreignずつ。
外部厳密有理診断 MULTIROW-BLOCK-DIAGNOSTIC.json は固定7 nativeのradial核5次、cross5×2行の10×10縮約det18。検証ソースはFourBlockCross1059（全式linear_combination）、CrossTwo（同rawの2 foreign一行）、Native（selected nativeの両arms＋残り6 pure radial）、Schedule、SharedRaw、LocalGale、LocalToFull、Grid。Γ固定・masked yの全テストを同一raw上へ引戻し、最終grid_of_gale1920の消費を用意。未受理の状態はカーネル検証済みと数えない。c17の直接分割は整数容量により最短候補がない（b=3+3+3、R=7+7+8等で残余ブロックの必要次元が超過）、全体幾何否定ではない。

### c17の個別物理split不足の克服候補（後続用、未受理）
全22印の一固定splitを要求しない。Γ=2行×9印と3行×13印の二つの局所テスト。各期間のwitnessは別の物理splitでよく、通常GaleBlockのgeneric rank-openを全原rawに引戻して共通点を取る。b=3+3+3、native=7+7+8（局所radial核5,5,4）。2行9印のnative配分(4,4,1)、foreign(5,5,8)。3行13印のnative配分(6,6,1)、foreign(7,7,12)。5次核の前2blockに対し既設計cross5/2行、3行periodではさらにcross2/1行。4次核の8-native blockはcross4一行において4つの異なる一次kernel lineが独立となる実配置を要す。Γの各二方向の非平行な二重ラベルへ同じlineを割当てて2行8印を消去、3行periodの第三行4印を同様に消去する。必要native Ann零は同じ座標構成＋余分1 radial markでgeneric。まだcross4実証人・共通raw・期間分割実消費は未供給。この案の成立は旧split容量敗北とは別問題。
c17のcross4外部厳密有理診断も取得: CROSS4-BLOCK-DIAGNOSTIC.json。上の同じ7 nativeへ第8印 x=(0,0,0,1),y=(1,1,0) を加える。5自由座標に対し第3自由座標＋(第5自由座標)/2=0。既cross5のforeign x[0,1,2,3]における一次交差line 4本の階数4（有理厳密）。これはLean未受理だがc17局所証人が具体化したため、次の工程は8-native cross4一行のlinear_combination消去とperiod別mask共通raw。これ以上の無目的数値探索不要。

## 最終時間配分（親指示）
Scope全否定群、c17大規模検証は今回終了時刻制約により未起動ticketを撤回し保存。c15の実GridSpanへ限定（Geometry-r2依存群優先）。P47での非空性は未受理。再開候補: FourB9TrueTop1059、B9NoGrouped151059/B9NoGrouped171059（外部全探索と異なる解析的幅profile証明）、B9_15_/B9_17_各cut否定群、PendingB9C15P47Actual1059.lean / PendingB9C17P47Actual1059.lean の消費。P47版はgeneralFirstExcessAllHit1059、balancedVariableHit1059（7≤a必要）、five510Hit1059（a=5条件）も追加。最新根が変われば新cutを別途照合。

## 最終的に受理した無条件実出口（11:26–11:27 JST）
RectangularH3.Four.Multirow.grid_four_b9_c15_multirow1059 : GridSpan 4 9 15 21
  Geometry-r7/FourB9Grid1059.lean
  strict2.791秒/2599124KiB、audit2.263秒/2574036KiB、独立K6.091秒/2276612KiB、exit0、許容3公理。
  object SHA256 3258f8f3862b7c6f121788f597cc1f6732f4797c23bf106dce0dff3176c7c154。
RectangularH3.Backwards107.valid_four_b9_c15_multirow1059 : Valid fourB9C15MultirowHit1059
  fourB9C15MultirowHit1059 := fun a b c => a=4 ∧ b=9 ∧ c=15
  Geometry-r7/FourB9Valid1059.lean
  strict2.348秒/2804528KiB、audit2.455秒/2780636KiB、独立K6.678秒/2472044KiB、exit0、許容3公理。
  object SHA256 daba96721208667f02a00529dda63c43f0c9f86c7645f7c4cd24d25e7d6e721e。

同一rawの実多行Gale証明は外部数値満階数の信頼ではなく、全物理核係数のlinear_combinationと純多項式非零有限積、実Γの元接行列GridSpan消費である。下記受理依存を分割保存:
- Geometry-r2/FourBlockRadial1059.lean: 7 native標点のradial核5自由座標読戻し。
- Geometry-r2/FourMaskedGale1059.lean: 実owner y-maskを多項式に先に適用したGenericとinjective rename。
- Geometry-r2/FourNativeWitness1059.lean: native1印の両armsと他6radial pure座標から Ann=0。任意native labelによる正しい実ラベル再配置。
- Geometry-r3/FourBlockCross1059.lean: cross_five_two_rows1059、同じ7 native上のforeign5、2本のΓ行からF全零。object0725a29f...。strict7.541秒/2467644KiB、標準3公理＋独立。
- Geometry-r3/FourB9Schedule1059.lean: owner coverage、foreign5、foreign2のラベル復元と同じ固定Γ係数照合。object b2d639cb...。
- Geometry-r4/FourBlockCrossTwo1059.lean: cross_two_one_row1059、foreign2の同じradial核1行消滅。object84314ac4...。
- Geometry-r5/FourForeignWitness1059.lean: foreign_five_masked_witness1059/foreign_two_masked_witness1059。原native7と外国ラベルの実埋込・mask保存。object63f79d27...。
- Geometry-r5/FourB9SharedRaw1059.lean: b9_local_common_raw1059 : ∃ z : RawFull1059→ℂ, ∀ t, allLocalTests1059 t (rawX1059 z) (fun p j => rawY1059 z p (t,j))。owner三者の全native、foreign5/2が真に同一raw Xと各owner物理Yブロック・固定Γ上で成立。object16dc8894...。
- Geometry-r5/FourB9LocalGale1059.lean: b9_one_block_gale1059、全21ラベルの局所Gale。object83f2bce5...。
- Geometry-r5/FourB9LocalToFull1059.lean: masked_sum1059, block_ann_of_full1059, b9_full_gale1059、全物理4×9・21印のGaleDirect id gamma1059、実元6Γ行・各接行列armの読戻し。
- Geometry-r7/GridとValid（上記）。旧Grid LP不足とid/lambdaの型失敗は保存、同一失敗再走なし。

公式cut: 今回a4の新しい公式根はなし（0）。P47以降のb9 Scope+Cap実生存全否定が未受理であり、親決定により新公式cutを次回へ残す。c15の数学的GridSpanとValidは無条件かつ受理、再証明不要。c17についてはC17-PLAN.ja.md、CROSS4-BLOCK-DIAGNOSTIC.json、PendingCrossFour1059.leanの確定実候補を参照。残る一般a4のs≥3、b≥10の幅制約は既受理four_p40_width_bounds1015と今回four_p44_uniform_period_deficit1059を使い、単一一行uniform periodの能力不足を解消する多行実幾何が必要。c17の2/3-row period別実witness構成を完成し、一般e2/多行へ拡張する場合も同一原rawと標数0の正当な接続を維持する。b9一方の解決をa4全称解決と数えない。

11:27前に新規投入終了。原本・旧受理未変更、公式提出なし、子によるGit操作なし。未起動Scope/算術群は再開用に保存しticket撤回。
