# FIRSTAXES / 短幅 22:53 継続

基点 P16 `RectangularH3.Backwards107.official_after_odd_four_short_shift2159`、native/fresh olean 8fab2f402481a8baac2bad81c50b6d4b62e3f0546c9f423d86f3cec4270d819c。受理済みP8/P13–P16・旧有限証拠は再走していない。a9旧pure cyclic障害を再探索していない。

## 実配置候補
- `Even4Active/{PureRawMiddleActive2253,PureSlotsActive2253,PurePlanActive2253,PureCanonicalActive2253}.lean`。従来の全クラスwidth条件を実際に券が存在するクラスだけへ局所化。同じ donor allocation、raw original roster、complete receiver chart を維持する。唯一の width 使用箇所に `i : Fin (Q j g)` があるので `0<Q j g` は本当に供給される。受理済み原モジュールは改変しない。
- `Even4ShortActive2253.lean`: 全 m≥4 で `GridSpan 4 (2*m) (2*m+3) (4*m+1)`。M=(m+1,m,m,m),幅=(1,0,0,1), +3 配送。0,1のスロット数t=2、幅0のみ。2,3はt=3、幅1のみ。位相変更・別配置混合なし。rank は尺規境界ではなく両側の厳密なceil。 `Odd4ShortActive2253.lean`: 同一消費型で `GridSpan 4 (2*m+1) (2*m+4) (4*m+3)`、M=(m,m+1,m+1,m+1), 幅=(0,1,1,0), 幅1は0,1に送る。
- (4,10,13;21) は simple Matching/Pencil/Spare および oddPencil/MixedThree を通らず、c+1でR=22。(4,8,11;17) は旧 oddPencil t=3,u=2 で除外済みなので検証前撤回。実1104→P16 Scope+Cap は同dirの `FirstAxis41013*Live2253` ticket depend chain（受理前はliveと記録しない）。`FourShortCut2253.lean` は両格子入力受理待ち、単一の a=4,b≥8,c=b+3 公式cut案。偶数側だけの `Even4ShortCut2253.lean` 保留。P16以降の根が先に確定したら最終consumerだけ載せ替える。
- `A557R2/FirstAxis557*Live2253.lean`: (5,5,7;12) b<c<L の実残存テスト。単純旧算術ゲートでは除外されないが、正式Scope+Cap未確認。有限体候補は生成していない。
- `Odd5/{Odd5ShortShift2253,Odd5ShortRank2253}.lean`: m≥4 の `GridSpan 5 (2*m+1) (2*m+5) (5*m+4)` を既受理共通 OuterShift のみで実装。M=(m,m+1,m+1,m+1,m+1),幅=(0,1,1,1,0), +3。候補(5,9,13;24)は完全なScope未確認、公式cutは未作成。

## 重複除去・共通rank
- `OddT2/OddShortUniform2253.lean`: P15/P16の両方を h≥2,0≤e≤3,a=4h+e,R=am+3h+e の同一式にし、D=4m+2a−1 で `expected=R ↔ a*(2*a−3)<(4−e)*D`。e=0 は 4 の約分と展開で旧 (h−1)(8h−1)<4m+2h と等価。算術整理で公式新除外ではない。
- 奇数幅 b=2m+1、c=L+2、r=a(m+1) なら既存 Spare（旧0243公式cut）: `r+(r/a)L(b,c)−bc=a−1≥0`。従って候補(6,11,17;36)は新残存でない。rank gate a(a−1)<4m+2a の補集合で別実配置が必要。偶数幅 b=2m、c≤L、r=am 同様に `r+(r/a)L(b,c)−bc=m(L−c)≥0`。候補(4,6,7;12)を含む当該plateauの既定検証は開始前停止。未投入ソース/ticketを `OddT2/Withdrawn/` に保全。集計上new cut 0。
- 真の gate 外の奇数 c=L+2 候補: (5,5,10;14), (6,7,13;23), (6,9,15;29) は simple Matching/Pencil/Spare 外だが native 全Scope未確認。未確認を live または証明済みと数えない。a4 b5は祖先のScope-only空で固定。a4の本担当a4候補は既受理447/469を含めない。

- `OddT2Residual/OddT2Actual67132253.lean` は odd t2 真のrank-gate外 (6,7,13;23) の物理データを直接実装した単一・未検証module。幅1の4点 donor1,2をreceiver0に集めQ=8としβスロット2ceil(8/6)=4、3→1、4→3。幅0 donor0→2, 5→4。既受理 grouped plan と同じ実rosterで消費する。1104 prefix試行待ち、単なる外部数値ではないがStrict/K未実施である。

## 受理追記（14:06 UTC）
- active-only physical chain 4モジュール strict/audit/K受理。最終 `RectangularH3.EarlyTransport46.grid_of_canonical_pure_physical_plan_active2253` object 8ba7eb9af5e4c225308a6cc9ef8bbaa8ff62d99703a7d0f380535cc07b383296、strict 2.300s/2654572 KiB、audit 1.664s/2623492、K 2.649s/2320132。
- even a4 `RectangularH3.EarlyTransport46.grid_even_four_short2253 {m : ℕ} (hm : 4≤m) : GridSpan 4 (2*m) (2*m+3) (4*m+1)` R2 object 6350ecf4d3adb107fdbc8412cedc519dc6bb7debe19c95b86f8576f04c97bc78、source 833a3c6887afa8147f8768578ba64629c432c7e4893dc36c2785093f62d01dd6、strict 3.569s/2693192、audit 1.740s/2628048、K 2.845s/2323232。
- odd a4 `RectangularH3.EarlyTransport46.grid_odd_four_short_axis2253 {m : ℕ} (hm : 4≤m) : GridSpan 4 (2*m+1) (2*m+4) (4*m+3)` R2 object 753af8d011c76cfe24f19e53ec1c227523ac071801daeac0b09bd7b4e8187d4f、source 157d55df10844731f9d0e8ef36ccc265c466d1aa5d71695d4e0389deb35dd524、strict 3.801s/2695436、audit 1.933s/2627492、K 2.912s/2323340。両R2実ソースは Even4ActiveR2。標準3公理。
- odd a5 `RectangularH3.EarlyTransport46.grid_5_odd_short_shift2253 {m : ℕ} (hm : 4≤m) : GridSpan 5 (2*m+1) (2*m+5) (5*m+4)` paired object f0258222c2c319d34eb57b6e87562bb58b92728a9a576583d9ed928b26e85e49、source f07fbd92ecc910502dca2b3c5bb576dd659b584656a7af28ed0dbdb49540c266。a5のrank/生存/公式消費は別。
- a4 (4,10,13) exact 1104 ancestor strict/K受理 object 2bb7c3b8f437c452020e40526b66d9468cbb2c627662b456ff72eeeed970f1c6。この時点ではP16生存・cut未確認。
- a4 (4,10,13;21) exact P16 live `first_axis_41013_p16_live2253` object a9ed71bb1cc79a2df96d3365e498271564cb3569aea728ef678493c994331341、strict2.387/audit2.109/K3.095s。P37/P4 R2では旧OddPencilの予算式に正しくLを展開、既受理1104の再走なし。
- P17 native/fresh同一 df813e8e03370c328adcf3ceaf323de25b2dc1d07c9872cafd855a94b42b1efe。`official_after_four_short_shift2253 : H3Exact ↔ Ends scopeAfterFourShortShift2253` で a=4,b≥8,c=b+3 を累積実除外、(4,10,13;21) が真の非空例。exact graph/log/axiomsは FreshClosureFourShort2253/RESULT-P17.md。firstAxes/early/smallDeficitのみ交差し、他13葉の全閉鎖を主張しない。

## P17後の実候補（14:14 UTC）
- P17は研究コミット 4c7bdad4b319d6560adbecb771a5f590b49c46ce に保存済み（root報告）。P17 exact-delta SHA d7239d106d12d3d754734d62e71936025437e8d32d0ee5b536f62afac62653fa。P17保存時点の全receiptは `FreshClosureFourShort2253/ACCEPTANCE.tsv`、更新作業は本STATUSへ追記、封印済みarchiveの改変なし。
- a5 odd m≥4 geometryおよび正確rank `expected_odd_five_short2253`（後者 d8b2c929bd556fe1a3b5e5e1396ab16110c5cd15cd0525c4fe6318d0007bd795）両検証合格。(5,9,13;24) は1104 prefixまで受理、P16 compact live ticketで実旧分岐を順に否定し、P17 a=4 hitへの非交差を消費する `Odd5AfterFourShortCut2253.lean` は保留。a≤12,c=L+1かつ E=5m+1 ≤ 3b のため firstAxes/early/smallDeficit にのみ交差。
- (6,7,13;23) odd t2 gate（a(a−1)<4m+2a）は m=3 で不成立。1104 prefix strict/K object b4b84a35ad1713ab5abdbf80ee3401c1ed1c000049aeec064816cb12b81f2cca。P16 compact actual live ticketと、共通実標点に全rankを与える `OddT2Actual67132253.lean` はキュー待ち。単一seedの有限体計算ではなく6 donorsの物理grouped plan。
- a7 odd t4: `Odd7T4/OddSevenT4Active2253.lean` m≥46 の `GridSpan 7 (2*m+1) (2*m+10) (7*m+11)`。U=(2,2,2,2,1,1,1), w=(3,3,3,2,1,1,2), +4 実配送、各受信側のactive幅のみ 2w+1≤t。正確rank下限 N−D(R−1)=2m−90>0。原 roster 上で同じ active consumer を再利用。候補 (7,93,102;333) は別途root担当の1104 scope、未確認。m≥46 なら第一辺13未満、c=L+4、E=7m−4>3b: firstAxes/early のみ交差する。公式cutではない。
- 以後は root のP18 `official_after_below_two_symbolic2253 : H3Exact ↔ Ends scopeAfterBelowTwoSymbolic2253` を消費。P18 fresh/native exact object 656da0ea91c6945926941b938cc206e7e8ed9b14a09934fe9d3b5a0951bb4f35。a5,6,7は最小a=10のP18 Hitと非交差。追加候補の最後は P16 から P17/P18 へ `Cap` を明示的に輸送する `Odd5/P18/Odd5AfterBelowTwoCut2253.lean`, `OddT2Residual/P18/OddT2Actual6713AfterBelowTwoCut2253.lean`。両方ともhold、旧P17単独版は最新cutには使わない。
- P19 a5 odd native/fresh 同一 object 7f6209fb3dc2af99022d6c8e80d22aebde45f8e63786a3599bf651c143181025。P18を実消費、m≥4,a=5,b=2m+1,c=2m+5,rank5m+4 を累積公式切断。(5,9,13;24) のP18非空性を認証。厳格/独立/原オブジェクトSHAは FreshClosureOdd5AfterBelowTwo2253/RESULT-P19.md。
- 14:19 UTC時点で奇数幅 rank共通整理、(5,5,7)、odd t2 gate外 (6,7,13)、a7 odd t4の未投入ticketは PAUSED-2253/ に原SHAを保全。公式追加cutとしては数えない。既受理1104証跡・P17/P19証跡は変更しない。
