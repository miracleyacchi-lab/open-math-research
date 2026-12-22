# 中央X.2 (0411) — 実Hall・原rawの同時性

0338既受理をSHA照合で再利用。単一dispatcher、既定22/17s、M3350、床4450000、標準3。既受理の再検証なし。

## 新受理（途中 19:23:29 UTC）
- MixedOwnerKernelR3/X2MixedOwnerKernel0338: x2_mixed_owner_frame_range0338, x2_mixed_owner_kernel_rank_open0338. 同一実source determinant/ambient bank rangeと真の隣接商の下で、実cofactor frameの像が実owner plane内、真の商合成の核は指定Wのbasic lift。R1/R2の未使用変数・omit構文順停止を修正。strict3.458s/2441116KiB audit1.541/2392792 K11.769/2108648、3公理。
- MixedChartKernel/X2MixedChartPhysicalKernel0338: x2_mixed_chart_physical_kernel0338. 原raw ambient全owner単射・二相和⊤・全source detと実Y単射から NativeKernelCondition0203 Rec Pnext を実供給。Pnext は元隣接ownerの商、別の任意補空間ではない。strict/K/audit受理。
- MixedActualYTop/X2MixedActualYTop0411: x2_mixed_actual_y_top0411. floor/slot条件と実局所source/Y証人から、gの本物のphysical全列を含め有限protected g-frames全てに共通のSYを選択する。hYtopの外部仮定を除去（他のprotected実frameの単射性は入力として保持）。
- 0338旧キューの MixedYOpen/X2MixedNativeYOpen0338 は0411で新受理。同じraw polynomialの全Y局所非零点から全Y単射Generic。0338当時は未受理のため今回の新受理に区別。

## 最終出口から逆算した次の義務（現時点で未受理）
- actual full guard: SourceOpen R2 (旧R1はunused-instance警告), PivotOpen R2 (旧R1はbind₁ import不足) を経て MixedActualFullGuard/X2MixedActualFullGuard0411 を消費。これは旧0338 actual local slot capacityの下で全owner source/Yとpivot・本物のker・全ambient pair/tripleを一つのraw環のGenericの積にする。SYは既受理の実Ytopから選ぶ。hLoc/hTopは仮定に残さない。現在2 ticketは-1272で待機中、最終consumer sourceのみ。
- 同じ実rawでの選択行：MixedSelectedProjection, SelectedRoster は実[Ug | Y_selected] determinantから真のg商の選択basic全射とそのままのrosterを供給する候補。普通none/pointed選択のGeneric因子は0338キュー、starless jはStarlessBanksR2/FixedThreeBanks→StarlessLiteral→StarlessRawOpen。marked j & pointed gはxinput担当と連携。例外B′<VにはExceptionalFibreLower（同じ選択basicの全third fibreの次元≥dimB′·ℓから実rank増分）候補；完全飽和を無理に要求しない。
- MixedSameRawRank は実marked-j H0 witnessで必要な同一tのnativeProfileMatrixとphysical Pの全free rank読戻し候補。旧active-owner rebuildingを使わず、原rawを保持したままB′の実階数も保つための直接消費器。xinputへ伝達済み。
- MixedHallActualProfile: accepted mixed hInv、実H0 rank witness、実block determinant opensから共通Generic上の最大H0/owner-count profileおよび全選択K-set飽和を供給する候補。全owner同時、例外、未使用nonbasicの実移送は残る。Radoの実消費未了。
- 最後の物理行：SlopesR2/RoutineShiftR2は真の原点でbasic/star固定、qのみanchorからηで分離する共通guard。ScaledRow/UnscaledRowR2は実A,Bの同じ(54)列、ηスケール、実補償のdenominator を合成する候補。ActualRowTable は実原 donor/receiver P,Q/first-axis targets/補償係数から物理Lとdp,Npを定義し、hDiag/off/readを行型から供給して既合格 x2_hall_same_row_denominator0258 へ渡す候補。local transpose injectivity (実Hall+carry) は入力；原secant tangent membershipへの消費・実dGuard全owner・new h0/hRead は未受理。外部の行列完全性を仮定した証明を実証明と呼ばない。

新規無条件GridSpan 0、中央公式cut 0。全H3Exact 未完。

## 19:26:32 追加受理
- MixedPivotOpenR2/X2MixedPivotOpen0338: x2_mixed_pivot_open_from_y0338. 実固定SYのYtop証人と原slotに実現した slope/anchor/Ztop を同一mixed rawの非零多項式積で供給する。strict2.750s/2455108KiB audit1.545/2404036 K8.610/2118760、標準3。
- MixedSourceOpenR2/X2MixedNativeSourceOpen0338: x2_mixed_native_source_open0338. 各owner実source detの証人から、同一原raw上全source det非零Generic。strict2.681s/2447592KiB audit1.828/2409056 K8.813/2122860、標準3。
- 6つの実provider（actual Ytop、hInv、source、Y、pivot、chart kernel）の受理票SHAを全部照合し、MixedActualFullGuard の実消費ticketを19:26:32 UTC提出。-1272。まだ未受理なので全原Generic Guardの完成とはしない。

## 19:30:36 UTC 本命の実消費受理
MixedActualFullGuardR3/X2MixedActualFullGuard0411.lean, RectangularH3.X2.x2_mixed_actual_full_guard0411. R1はΩ記法が名前付き引数構文と衝突、R2はlet Rec未使用 warningAsErrorだけでstrict停止、R3はlet名の修正のみ。strict3.935s/2488916KiB audit1.736s/2428152KiB independent11.282s/2150652KiB、標準3、公理・受理票・source/olean SHA確認済み。src d892c56026498b4beb6dc1919cca38b043e20d18a6d6ed74810a92daa3a89c5d obj bb5ea579ecd2b6e811f52579ebcfdcb60301e7806d80f8c366c2f3b1aaa747d0。

定理型の実仮定：balancedOwner100 a R を M、next=finRotate a、out=G.trans next。ha:0<a、u≠next u, u≠out u,next u≠out u、全hD:2≤M u+M(next u)-b、hDout: 同差 < b-M(out u)。star Option、none→IsEmpty WP。元e:F u≃W u⊕(WP u⊕OC u)⊕EC u、hA:card W u=M u+M(next u)-b、hO:card(WP u⊕OC u)=M u+M(out u)-b、hM:M u=card(F u)、hDcap:card WP u≤card W u、hBcap:card W u+card WP u≤card B u。g≠p、SZ固定、有限protected frame family Yg の各単射。結論：∃ SY, (∀l, frameTop SY (Yg l) bijective) ∧ Generic(fun t : Raw→ℂ => x2MixedNativeGuard0338 star e NB OB MB g p SY SZ Pnext t ∧ (∀u, cotypeOwnerEval1352 (t∘Sum.inl) u の単射) ∧ (∀u v,u≠v→U_u⊔U_v=⊤) ∧ ∀u,Disjoint (U_u⊓U_next) (U_u⊓U_out))。Raw は元ambient owner matricesと元cotype slotsの和、Pnextは元neighbor quotient。抽象 hLoc/hTopなし、実owner局所source/Y証人、実Ytop、源・Y・pivot・ambientの有限非零積、実NativeKernelConditionの消費を一体化。

これは真の元mixed NativeGuard Genericを供給したが、全(77)のoutgoing D0/D*回避またはmarked-WC全維持を一般に無条件証明したものではない。全選択row minors・最大H0・profile/Hall/Rado・carry/例外・物理全行M,d,L、h0/hRead、元GridSpanは残存。これらの仮定をGeneric成立だけで消したことにしない。旧MixedOutMarked候補は実cofactorからmarked D*W′ image in Outを直接供給する予定であり、未受理。新規公式cut 0。

以上0411で7 paired（うち旧0338待機キューからYOpenが今回合格）。既受理の再走なし。

## 19:32:19 UTC 実選択列の消費受理
MixedSelectedProjectionR2/X2MixedSelectedProjection0411.lean の x2_mixed_selected_projection0411。実ambient g銀行と実native Ytopにより、真のnormalized P_gの核 = 元Ug を導き、原rawの評価済み [Ug | Ypick] det非零から、同じnormalized行の元選択basic列のFintype.linearCombination全射を証明した。R1は idの名前衝突とmap_sumの形、R2で同一型の等式を修正。strict3.100s/2470640KiB audit1.564/2413920 K8.609/2133856、3公理、source08e0fc8afbffd02e0731e6530570883bb10f5fe3e6d93da8a4128c955ad3e901 object ab5a2052971d36c56fe127c35171f71d1ec997da6442a451d780ca1f0c6b274f receipt 4/4一致。
MixedSameRawRankR1はnativeProfileMatrix0245 import不足、R2は論理証明と標準3公理表示が通るが未使用Fintype Iphys warningAsErrorでstrict停止。R3は未使用instanceのみ除去。最後のretry以降の新規queueは出さない。

次回は実selected determinant Genericの普通none/pointed/starless-j・marked-jの証人と、上記FullGuard・SelectedProjectionを同一raw有限積に固定し、selected rosterと原H0最大階数、owner-count profileを実消費する。marked j のB′<Vでは同じ実basisのdimB′から増分のみ取り、飽和を勝手に仮定しない。全Hall、nonbasic/number/carry/exception、実physical short row table→d,M,L のh0/hRead、元接行列への復元、GridSpan/Valid/公式cutが残る。中央の無条件領域定理はまだない。

## 19:32:44 UTC 同一原点rank読戻し受理
MixedSameRawRankR3/X2MixedSameRawRank0411.lean の RectangularH3.X2.x2_mixed_same_raw_rank0411。元raw t、実P全射かつ ker=real g frame.range、実NativePivotGuard、任意の元選択sを入力に、同じ評価済み nativeProfileMatrix のrank = そのままの原donorをPと実native Zでprojectした augmentedFreeThird0134 rank。active-slot rebuildや別のraw証人選択なし。R1不足import、R2未使用instanceを修正。strict2.842s/2454944KiB audit1.526/2407108 K8.510/2121268、標準3のみ。src f042be943c0c33b2294ba404cb90853f02d07da0270ab11d835a66a30eeac233 obj cba90b31a1284a14dcc40bb54815628d54d592aa26f97ce8ec87fcc3f136a31e、receipt全一致。marked-j担当へ通知済み。

最終9 paired（旧0338待機YOpenを今回受理したものを含む）。全Hall完成・無条件GridSpan・公式cutは0。19:32:47 UTC以後新規ticketなし。未受理候補を次回の最短依存に限定して再開する。

## STOP直前の旧queue追加受理
0338時は未受理の FixedThreeBanks/X2LiteralThreeFixedBanks0338 が今回合格。x2_literal_three_fixed_banks0338：三つの原ラベルj/i/gが相異なり、与えられた固定Uj/Ui/Ugの各dim=Mおよび全owner容量≤bの下、元ambient xの全owner次元と三固定owner planeの文字通り一致を供給。strict2.194s/2303548KiB audit1.592/2267956 K7.729/1989284、標準3、source d8fec031108659e3d4812cdef4d72aad54475f390240c516399251fbe6011b68 object a5dd4cddb5b2df03d256f2e21503bb97811e388b5011194248e1e88cdb855d8f、receipt全一致。これで最終10 paired (0411 stage8 + 0338待機queue2)。公式cut0、全Hall未完。
