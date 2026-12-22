# 長方形H3 継続2113（2026-12-22 JST）
基準 d4f29251ecdaff8be469d523fe4e3340e84adb8f。研究ブランチ research/rect-h3-global-lean-plan-20261219 のみ。第4版・統合稿・V24、原受理物固定。公式提出/PRなし。
最終目標 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3 は未証明。13葉の全域閉鎖0。共通義務 Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)。祖先Capを保持。

## 公式根の受理
P8 = afterHit scopeAfterEvenShortShift2033 evenT2ShiftHit2113。
RectangularH3.Backwards107.official_after_even_t2_shift2113 : H3Exact ↔ Ends scopeAfterEvenT2Shift2113。
Hit := ∃m,7≤a ∧ 7≤m ∧ b=2*m ∧ c=2*m+a ∧ expected a b c=a*m+(a+1)/2。
RectangularH3.EarlyTransport46.grid_even_t2_full_shift2113 {a m : ℕ} (ha : 7≤a) (hm : 7≤m) : GridSpan a (2*m) (2*m+a) (a*m+(a+1)/2)。実P7残存(7,40,47;144)。P8 object a823032660c935a4782aff442529fbde01afb353cd760398455d1af06a9fd8a2。空選択6724本体/11715付属、strict2.566s/3415720KiB、audit2.375s、K2.925s。c−L=2、E−L=2とは別。
P9 = afterHit P8 firstAxis556Hit2113。
RectangularH3.Backwards107.official_after_first_axis_556_2113 : H3Exact ↔ Ends scopeAfterFirstAxis5562113。
実P8残存(5,5,6;11)。RectangularH3.FirstAxis556.grid_5_5_6_2113 : GridSpan 5 5 6 11。150行×176列の法5元実接行列、r≤24汎用3r疎積carry-safe checker、全11群実検証を消費して標数0へ輸送。P9 object bde41d470d7278b5bec94451de2f712a9001a75e00383cdbd43f1bc7654afd2c。空選択6744/11715、strict2.398s/3416652KiB、audit2.247s、K2.906s。
P10 = afterHit P9 odd7ShortShiftHit2113。
RectangularH3.Backwards107.official_after_odd7_short_shift2113 : H3Exact ↔ Ends scopeAfterOdd7ShortShift2113。
Hit := ∃m,17≤m ∧ a=7 ∧ b=2*m+1 ∧ c=2*m+7。
RectangularH3.EarlyTransport46.grid_7_odd_short_shift2113 {m : ℕ} (hm : 5≤m) : GridSpan 7 (2*m+1) (2*m+7) (7*m+6)。expected_7_odd_short_shift2113 {m} (hm : 17≤m)を別受理。実P9残存(7,37,43;132)。P10 object 91542ae051023286c194a5e3e47426abd3578272c569954d380c052d320dda47。空選択6750/11715、strict2.313s/3424784KiB、audit2.347s、K2.847s。
P11 = afterHit P10 firstAxis9BelowSplitHit2113。
RectangularH3.Backwards107.official_after_first_axis9_below_split2113 : H3Exact ↔ Ends scopeAfterFirstAxis9BelowSplit2113。
Hit := ∃m,5≤m ∧ m≤12 ∧ a=9 ∧ b=2*m ∧ c=2*m+8。旧q=3の単一shiftの四連続被覆でrank=9m+2(h=2)は供給不可。幅1の4ドナーから各主受信者にm−2、余り2,3,2,3を特別受信者g=2へまとめる。purePlans98_of_grouped_nextとgrid_of_canonical_pure_physical_plan101を実消費。
RectangularH3.EarlyTransport46.grid_9_even_short_below_split2113 {m : ℕ} (hm : 5≤m) (hm' : m≤12) : GridSpan 9 (2*m) (2*m+8) (9*m+2)。全8形式の臨界一致も別受理。旧Scopeで実差分非空は(9,10,18;47)を証明。8形式すべてが新規に旧Scopeに所属すると断言しない。
P11 native/fresh同一 object b337cb85f8a9722cf4d6472052b3a5a604df390d0ecdf303374a39da692e69eb、source 3fc64e67b1e0253ca88c92aaa87da10140aeeb5f783e99dbba96531f263ad52d。6756本体/11715付属、strict3.535s/3423736KiB、audit2.311s/3382020KiB、K3.409s/3065508KiB、追加6 providers。
全rootは厳格・独立・公理監査、標準3公理、凍結親から空選択環境で再現。別機械のツールチェーン全再構築とは異なる。各exact archiveと P8〜P11-ACCEPTANCE.tsv、PARENT、RESULT参照。

## 旧P7の厳密なrank特徴付け（新cutではない）
RectangularH3.even_short_rank_data2113 {a m : ℕ} (ha : 7≤a) (hm : 5≤m) :
let q := (a+3)/4; let D := 4*m+2*a−3; let s := a−4*(q−1);
1≤s ∧ s≤4 ∧ a*(2*m)*(2*m+a−1)=a*m*(D+1) ∧ a*m≤q*D ∧
(expected a (2*m) (2*m+a−1)=a*m+q ↔ (q−1)*(2*a−3)<s*m)。
a=9,m=30不成立、m=31成立、厳格・独立受理。重複する偶数t3は旧AllFour、定数ロスターの偶数t0,t4は旧Spareへ帰着。新規幾何を再証明せず、Audit/SHORT-SHIFT-REDUNDANCY.ja.mdに記録。

## 残存義務
Audit/RESIDUAL-13-LATEST.ja.md、OfficialReplay/NEXT.ja.md、最終METRICS/CHECKPOINTSとOperationsを参照。BAND91と中央X.2を全域完成扱いしない。

## P12最終確定・既存枝の空性
P12 = afterHit P11 firstAxis10BelowSplitHit2113。
RectangularH3.Backwards107.official_after_first_axis10_below_split2113 : H3Exact ↔ Ends scopeAfterFirstAxis10BelowSplit2113。
Hit := ∃m,5≤m ∧ m≤7 ∧ a=10 ∧ b=2*m ∧ c=2*m+9。
RectangularH3.EarlyTransport46.grid_10_even_short_below_split2113 {m : ℕ} (hm : 5≤m) (hm' : m≤7) : GridSpan 10 (2*m) (2*m+9) (10*m+2)。rank一致は expected_10_even_short_below2113、実P11非空 (10,10,19;52)。3形式の無条件幾何は合格、旧Scope中の新規差分非空性は少なくともこの点を証明。
P12 native/fresh同一 object aa89133ea88b5ccd336b27215e075a827f51983d887b1684b77eabfa569176c1、source 04525506949353f8ba9fede04934a842c608a4b250ed76b6b7515790be3e30c0。6762本体/11715付属。strict2.741s/3422104KiB、audit2.403s/3384608KiB、K2.940s/3066352KiB。標準3公理のみ。P12が最新の唯一の現行公式根。新規公式cutはP8–P12の5件。全域証明の達成率ではない。
RectangularH3.Backwards107.first_axis_44_scope_empty1949 {c : ℕ} (hs : Strict 4 4 c) (hp : scopeAfterFirstAxis4471858 4 4 c) : False。
RectangularH3.Backwards107.first_axis_45_scope_empty2033 {c : ℕ} (hs : Strict 4 5 c) (hp : scopeAfterFirstAxis4471858 4 5 c) : False。
両方ペア受理、後続Scopeは祖先への射影で空。既除外点からの空性確認であり新しいcutではない。
RectangularH3.EarlyTransport46.pure_odd_single_class_already_spare1949 {a b c r : ℕ} (h : PureNumericRoster1858 a b c r) (hk : h.k=1) (haodd : a%2=1) (hbc : 2≤b+c) : Packet.Multi.Spare.Slice a b c r。
単一クラスの周期2、奇周期により M_i=m が全iで一定。各クラス和からQ≤mの受信者を選び既存Spareへ還元。object d804f9cc3f58882f772c0f53be38f37a30abee1311fd2afc93b8c222731e20b1、strict3.011s/2748140KiB、named1.794s、独立も合格。これも既祖先Spareの再利用、公式cut増分0。奇数単一クラスの重複探索を終了。

## 中央 X.2 実データの確定成果（公式cutなし）
CapacityOneRaw、NativeLocalZ、同じ物理owner slotsとY列整合、絶対rankの元rawへの読戻し、制約内profile covariance、実fixed-Y outgoing selection、実exceptional frameとaugmented rankを受理。actual_short_primary_77_2113 は元 MassNative W/W′/N、第三商・固定Pg、元ラベルと必要な Y(N) 非零を構成。object 928cbc172c860bf91e5dcbe65657089a2fcf3598568a2da31c65fc4d0ec25777、strict6.756s、K15.721s。係数実読戻しの scaled/unscaled 両方も受理（obj878d7339… /684d492c…）、全行列のhReadではない。
最も重要な新規合格は RectangularH3.X2.x2_mass_one_raw_generic_guard2113（MassGuardCanonR5、source 856e2d9363a2c84e5bf445a408bbf29ca2e6b567242f2dca908befbd3b75aa37、obj 67d9c1457421b272b013e1e91869f7ee42fef141362389900f943ae36897855d、strict8.750s/2500708KiB、audit5.384s/2423808KiB、K14.381s/2133708KiB、標準3公理）。全ownerの元cotypeサイズ・pair/triple・single≤d・2d−single≤cardB・d<cardB・d−single≤o・元star・第三split・有限単射Y族の明示条件下で、同じanchored W/W′ (rank d,d−single) と元式(77)のNを保持し、一つのraw e/SY/SZ上の真正Generic NativeGuardと全g-frame top bijectiveを供給。単なる別のexistence seedを貼り合わせていない。
旧Mass objectとGuardを単純importすると同名private宣言 actual_77_rank_from_fixed_kernel_0245._proof_1_1 が X2JointSource770245 と X2CommonOutgoing77_0330 の両方に現れるため不受理。標準3公理を保つ正規の共通面で必要なanchored seedだけを消費し、既受理の原本は変更・再検証せず、独立カーネルまで検証した。r1欠落import、r2衝突、r3/r4の不足（最終r4 Infinite ℂ）、r5のみ受理。
残り：元実ロスターの全mark/starlessおよび容量（厳密基本容量が失敗する境界は別枝）、正のY(N)算術、i.Out=g.Nextの相互整合、j plain H₀ full-card、同一e/SY/SZの実g-frame・原Pg/z quotientの全active slot admission、各通常/例外augmentedの絶対rankを同一raw上で供給、有限積+Rado、同じM,d,Lのh0/hReadと元摂動接行列への全列読戻し。局所条件とGenericだけから全Hall・無条件GridSpanを推論しない。詳細な全仮定は Audit/DECLARATION-TYPES.txt（または分割manifest）、Audit/CENTRAL-2113.ja.md の実状態。

## BAND91 実carryの最終査定（公式cutなし）
初期15/42 W0〜12,W22,W33、終端1/4から、実carry W13,W14,W23,W34の4窓を追加。最終19/42 = W0〜14,W22〜23,W33〜34、終端1/4。残23窓 W15〜21(7),W24〜32(9),W35〜41(7)、3終端。旧pilot95と区別。raw91seed1、lag0、ZMod1009、134標点の同一Band91CoeffSystem1858維持。
RectangularH3.LowDeficit.BAND.band91_window13_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (hold : bandCarry1818 z 28 29 band91W12Post1858) : bandCarry1818 z 30 31 band91W13Post1858。
object dac85462b16622f6a2b8f9d8c6bba8c85c259bfbae86bf32cf1c1aec22806e61、strict2.480s/2670012KiB、audit2.235s、K4.097s。
RectangularH3.LowDeficit.BAND.band91_window14_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (hold : bandCarry1818 z 30 31 band91W13Post1858) : bandCarry1818 z 32 33 band91W14Post1858。
object 7343ecbf68b70cb6b0dd88aff75ba311cbe1c10d445eaf6dc87077acbd2ba592、source e931c261268628c97d269534401663fdab6b465db28d4d8dfd215e40dcd8a49e、strict2.692s/2672136KiB、audit2.088s、K4.461s。
RectangularH3.LowDeficit.BAND.band91_window23_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (hold : bandCarry1818 z 50 51 band91W22Post1858) : bandCarry1818 z 52 53 band91W23Post1858。
object 5a4d341331219df3af0e1a06266069b69ddd787ca38655e13770963cf2d98c05、strict3.158s/2631168KiB、K7.332s。
RectangularH3.LowDeficit.BAND.band91_window34_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (hold : bandCarry1818 z 74 75 band91W33Post1858) : bandCarry1818 z 76 77 band91W34Post1858。
object c5224fea81764c048a8b2f6fc67b311e15d7b1b29ea759e995451aaf2d0bb14c、strict3.459s/2631048KiB、K11.044s。
全四件、実物理Cの同一性から片方向kernel復元と同じactive/retired-zeroを維持する厳格・独立・監査受理。単なる数値rankや条件付き局所carryの未供給テープとは違う。各ブロック全体のhblockは残終端から供給する必要あり。
最新P12生存定理 RectangularH3.Backwards107.band91_live_after_below10_2113 : Strict 13 13 91 ∧ scopeAfterFirstAxis10BelowSplit2113 13 13 91 ∧ Cap scopeAfterFirstAxis10BelowSplit2113 13 13 91、object 0fa269797e96a6b02156fba9d7f6bfde8dccba588b70cfb9cc64a8edf28e4b39、strict2.796s/3419788KiB,監査2.317s、独立合格。BAND91無条件GridSpanと公式cutは未供給。
【drain最終】停止要求時進行中だった x2_native_physical_rank2113 も完全受理。obj4521c4f1f22f00cdb6efd520f771254ea8a6450fda761fc968ae438be9fb7680、strict4.789s/2430704KiB、audit4.708s、独立受理。これは全実H0/Hall witnessを自動供給するものではない。実rank envelopeの未受理候補は最後の h0 と coreMark の幅上界の型読戻しで停止、正確な入力rank witnessを実供給する義務を維持。全6担当、単一dispatcherを停止済み。
