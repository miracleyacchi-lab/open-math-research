# 担当D 1059継続：実packet compilerの受信幅制約
基点 P44、後続P45 scopeAfterFirstDeficitAll1059 を固定。旧t1..8・旧原幾何の再検証・Git・直接Lean実行なし。全検証は単一 h3-dispatch-2159, suffix -1059。元の accepted 物は変更していない。

## 新規無条件領域定理・Valid（strict/audit/K完全受理）
RectangularH3.Backwards107.variable_balanced_all_grid1059
    {a m p t : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    GridSpan a (2*m+p) (2*m+p+a-2+t)
      (expected a (2*m+p) (2*m+p+a-2+t))
RectangularH3.Backwards107.valid_balanced_variable1059 :
    Valid balancedVariableHit1059

balancedVariableHit1059 a b c := ∃ m p t : ℕ, 7≤a ∧ p≤1 ∧ 6≤t ∧ b=2*m+p ∧ c=b+a-2+t ∧ a*t*(2*a-4+t)+4*(a*a)≤m。
**従来の t≤2a−6/2a−12 を全4剰余で撤廃した。** これは旧active hitの再証明と異なり、実packetの最大長が受信幅以下であることを証明して同じ物理ラベルの幾何配置を構成した実GridSpan/Valid。全域を閉じたとはしない。公式cut増分は最新根への実消費後のみ計上。
BalancedAll1059 strict 2.606s / 2,805,968 KiB, audit 2.080s / 2,776,456 KiB, independent accepted, 標準3公理。source/olean/log SHA は BalancedAll1059.accepted。整数幅予算から 4(a+t)^2≤m の追加容量を直接導くので追加仮定なし。

## 実依存（新規、すべて paired）
occupied_middle_distinct98 の旧hS=2w+1≤eは packetModulo_injective の引数 plan.sz u.1≤e 一箇所のみ。PacketMiddle1059 で同一dst上の実packet幅を用い、PureRawMiddlePacket1059, PureSlotsPacket1059, PurePlanPacket1059, PureCanonicalPacket1059 で同じ元Finラベル、実packet中間・評価、補完、純積原点の既存証明を変更仮定だけに移した。
BalancedPacket1059：P≤M,0<P の下で k=M/P、r=M%k、長さ M/k+1 の r packet と M/k の k−r packet。各長さは P..2P−1、M≤k*e の場合 e以下。明示の Fin equivalence、連続start+offset が同じ元全M位置を一度ずつ覆う。BalancedShiftPlan1059：旧 route/legalを維持、元 PhysicalPacketPlan96 の全フィールドを具体供給。
grid_of_balanced_permutation1059 は旧 grid_of_active_permutation0338 の hSize のみ
∀ g, M (ρ.symm g) ≤ (M (ρ.symm g) / (w (d (ρ.symm g))+1)) *
  (c-(M g+M ((finRotate a).symm g)))
へ変更。配分・同じM/ρ・実中間等を維持。
BalancedRoster1059：幅上界 2*d_i≤t+2・prev幅上界・pay（両幅合計≥t）から D+1+2≤T（a≥7）を得、実packet長とスロットの余白を同時供給。m≥4(a+t)^2, D+1≤a+t のため quotient≥D+1≥remainder。元の整数費用/ジェットexitは既存方式。Zero/One/Two/Three の実ロスターを従来と同様に構成し t上限のためだけの旧hSizeの証明を除く。

## 数値候補・現公式根所属（未受理のものを区別）
(7,157346,157452;550888), m=78673,p=0,t=101。外部算術で真rank-top候補。t>2a−6、従来の明示的ロスター範囲外。P45の108 hitの全非所属は未受理、真liveとはまだ呼ばない。候補の通常NoHitを軽量ScopeOnlyで分割し、旧active/old grouped の必要条件を証明して消費する予定。旧groupedの必要式 K*(2*(a*b-r))≤K*r+2*(a*r)（K≤(c-b+1)/2）を使うと候補K=53で矛盾する設計。旧activeの必要式 6*r+a≤a*(c+2*b) は候補で矛盾。どちらも現時点型修正中、未受理。
P44上のa7正対角t1..4幅147と、c=Lの奇奇・m+1<h(h−1)へのScope直接縮約も軽量ScopeOnlyに実装、旧受理証明項の依存をchecked replay。失敗した初回は保存、再試行中。これらは既存cutの確認で新規除外とはしない。

## c≤Lの幅帰納、未証明入力
V24 §5.1–5.8は GridSpan a b c r → GridSpan a (b+2) (c+2) (r+a) の具体的証明。旧r組と新a組を同じ拡大rawに置き、新角 A⊗B+⊗C+、二帯 A⊗B⊗C+ と A⊗B+⊗C の商。各i行の角消去後の H_i={Σγ=0}, D_i(γ)=(Σγ_j(u_j−u_i)/(t_j−t_i),Σγ_j(v_j−v_i)/(s_j−s_i))。旧辺特殊化の帯商次元 D'_i=max(0,b−d_i)+max(0,c−d_i)。余裕枝 D'_i≤a−2なら各 i の新商写像の非零小行列、共有(raw)へ引戻して全i非零積。余裕なし D'_i=a−1 の低次行では確保辺・対応高次行・交差元omega・一次成分式(3)非消滅が必要。旧Sを特殊辺配置に仮定しないことが5.8に不可欠で、新商小行列式と元旧S小行列式の同一raw積が必要。今回は新packet無条件出口とその公式非空性を優先し、この新しい角帯商の全Lean入力は未完。単なる一般補題の増設を行わない。

## 11:13 追加受理
OldGroupedBudget1059（r2）：
RectangularH3.Backwards107.old_grouped_packet_budget1059 {a b c r K : ℕ}
    (hc : b<c) (hK : 2*K≤c-b+1) (H : ActiveGroupedGate0411 a b c r) :
    K*(2*(a*b-r)) ≤ K*r+2*(a*r)
を厳格・独立・公理監査受理。受信T_g ≥K は旧実sourceの幅上界 2*w+1≤c-b と元ラベルの保存、各送信者のnonempty行から導く。delivery hX と各正quotaの2w≤T_gを実消費。Q全量rを一度だけ数える。既受理旧Group proofの再走なし。
旧候補に対する grouped/active/cyclic の3否定を BalancedLiveGrouped1059 r3 で軽量ScopeOnly受理（他担当の既受理 FiveGap5ScopeGrouped1059 から既存含意を利用し、追加の上記必要式のみ正確なproof replay）。候補の残る全hit否定は検証中。これらだけではまだScope所属ではない。
親が P46実公式rootを接続：RectangularH3.Backwards107.official_after_balanced_variable1059 : H3Exact ↔ Ends scopeAfterBalancedVariable1059（BalancedCutP451059.lean）。同じ cut object SHA 03ddd5d31e61c8931a8b99065ad50d11ee1b14c873a13b507065ee68d42e3205 のfresh selection再生を確認。P45からの切断である。候補非空証拠は別途。

## 11:18 P46の真残存幅縮約（paired）
RectangularH3.Backwards107.p46_positive_width1059 {a b c : ℕ}
    (ha : 7≤a) (hc : L a b+6≤c)
    (hp : scopeAfterBalancedVariable1059 a b c) :
    b/2<a*(c-L a b)*(2*a-4+(c-L a b))+4*(a*a)
RectangularH3.Backwards107.p46_outer_positive_width1059 {a b c : ℕ}
    (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b)
    (hc : L a b+6≤c) (hp : scopeAfterBalancedVariable1059 a b c) :
    L a b+9≤c ∧ b<2*(a*(c-L a b)*(2*a-4+(c-L a b))+4*(a*a))
P46PositiveWidth1059 r1 strict/audit/K成功。旧p43_outer_through_eight_no_scope1015をそのまま祖先経由で供給した。各固定正対角 t≥6 で厳密な幅上界。OUTERの全域閉鎖ではなく、t自体が大きくなる枝および非正対角は残る。
角帯商の次工程では、既受理 GridBase の ResearchVerification.Friedland.BoundedGrid.Grid.nonvanishing と quadratic_matrix、Target.grid_of_complex を再利用できる。旧空間の右逆 B_old と角帯商の右逆 B_new を各々一つの実証人から選択し、旧点→拡大rawへの旧Jacobi射影多項式 M_old(raw)、角帯を選ぶ行射影 M_new(raw) に対する det(M_old*C B_old), det(M_new*C B_new) を同一変数型の非零多項式にする。各証人は別でよいが両多項式の定義は同一rawである必要があり、積の非零を既存 nonvanishing に渡す。新角帯の右逆を有理写像のまま定義する必要はなく、辺配置で実商全射を得た一証人を通常の矩形小行列選択/右逆として使う。残りの本質は各行D_iを角消去・帯残差に正しく読み戻し、旧点の純積rosterで行分離を実供給すること、および不足1分枝の確保辺による一次補償。従来の数学上の仮定旧Sを辺配置に固定する誤りを避ける。

## 11:23 P45→P46の真非空性も完全受理
RectangularH3.Backwards107.balanced_candidate_no_all_p451059 :
    ∀ H ∈ p45ActualCutList1059, ¬ H 7 157346 157452
RectangularH3.Backwards107.balanced_candidate_live_p45_1059 :
    Strict 7 157346 157452 ∧ expected 7 157346 157452=550888 ∧
    157452=smallRankHigh0225 7 157346 (expected 7 157346 157452) ∧
    scopeAfterFirstDeficitAll1059 7 157346 157452 ∧
    Cap scopeAfterFirstDeficitAll1059 7 157346 157452 ∧
    balancedVariableHit1059 7 157346 157452 ∧
    ¬scopeAfterBalancedVariable1059 7 157346 157452

全108旧hitを6通常群＋Hard＋Groupedに分けて個別に否定し、同じ具体点・同じ実P45の一覧を List.forall_mem_cons.mpr の108段で合成。初回最終simp停止はリスト合成のみ、r1でstrict/audit/K成功。Hardのha projection/casesOn未登録は旧受理型の最小ha定理をchecked replayしr2で解消。旧Hit真を否定できないまま強制したことはない。
この点は t=101、p=0、m=78673、a=7、外部候補でなく真Scope/Cap付きのrank-top証人。P45→P46は実際に縮小。
Live/BalancedLiveFinal1059.lean source f4c22291b7344acf61885013381e932330c91b3af2093109b05f551c247b0115、olean 58b18ce8ff2865bf48614576caf3cbfa2468b5480f382648eb4fc4add133bf13、strict2.291s/2586336KiB audit1.576/2554744 K2.706/2255144、標準3公理。全個別否定のsource/olean/log SHA は Liveの各acceptedおよび ACCEPTANCE.tsv。この結果が親の既受理公式cutに対する非空性保証を与える。

## 11:24 旧Activeの一般上界と新領域の厳密な差
RectangularH3.Backwards107.old_active_packet_budget1059 {a b c r : ℕ}
    (H : ActivePermutationGate0338 a b c r) :
    6*r+a ≤ a*(c+2*b)
RectangularH3.Backwards107.no_old_active_above_packet_bound1059 {a m p t : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 2*a-6<t)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    ¬activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t)
OldPacketBound1059 r3をpaired受理。旧hSizeを全受信行で加えて、同じ実permutationの所有者数を厳密に一巡分合計する。旧rank式を供給すると t>2a−6 は矛盾。新Validは同一幅予算で旧明示的全剰余領域を厳密に拡大し、新たなt上限なし領域のこの部分は旧Active gateそのものの外側。旧Active任意証人全域を新Hitが包含するという主張ではない。strict3.294s/2824536KiB audit2.076/2770248 K3.750/2461428、標準3公理。

## 11:27 最終追加：旧cutの真Scopeへの直接消費（paired）
RectangularH3.Backwards107.p44_seven_early_positive_width1059
    {b c : ℕ} (hs : Strict 7 b c) (h1 : L 7 b<c) (h4 : c≤L 7 b+4)
    (hp : scopeAfterGeneralFirstExcessShort1015 7 b c) : b≤147
RectangularH3.Backwards107.p44_seam_remaining1059
    {a b c : ℕ} (hs : Strict a b c) (ha : 7≤a) (hc : c=L a b)
    (hp : scopeAfterGeneralFirstExcessShort1015 a b c) :
    ∃ h m, 3≤h ∧ a=2*h+1 ∧ b=2*m+1 ∧ c=2*m+2*h ∧ h≤m ∧ m+1<h*(h-1)
RectangularH3.Backwards107.p46_seven_seam_no_scope1059
    {b c : ℕ} (hs : Strict 7 b c) (hc : c=L 7 b) :
    ¬scopeAfterBalancedVariable1059 7 b c
a=7 seamの2候補(7,7,12),(7,9,14)を旧allPencilSpare・noncyclicの実定義で消費したため真Scopeは空。既存cutを再検証していない。c<L全体ではない。

RectangularH3.Backwards107.p46_outer_rounding_residual1059
    {a b c : ℕ} (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b)
    (ht : 9≤c-L a b) (ht' : c-L a b≤2*a-12)
    (hp : scopeAfterBalancedVariable1059 a b c) :
    let t:=c-L a b
    let δ:=4-(4*((a*(2*b+t)+3)/4)-a*(2*b+t))
    1≤δ ∧ δ*(a+b+c-2)≤a*t*(2*a-4+t)
RectangularH3.Backwards107.p46_outer_ninth_residual1059
    {a b c : ℕ} (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b)
    (hc : c=L a b+9) (hp : scopeAfterBalancedVariable1059 a b c) :
    42≤a ∧ (4-(4*((a*(2*b+9)+3)/4)-a*(2*b+9)))=1 ∧
      a+b+c-2≤a*9*(2*a+5)
旧一般ロスターの正確丸め仮定が成立すれば真Scope非所属の矛盾を直接供給し、丸め非成立の必要条件だけを抽出した。t=9でa≤41やδ≥2の全範囲は既除外であり追加幾何/有限証明不要。残るt9の正確rankがr0+1の枝は今後の一所有者追加ロスター候補、未証明。a7 seamとOUTER丸めはいずれも既存cutの実Scope縮約であって新規公式cut増分ではない。

11:27 新規投入停止。主担当のP46累積公式cutは真非空、OUTER幅縮約、旧Active外の一般必要条件、a7正対角とseamの真Scope縮約、OUTER t9丸め必要条件を受理。c≤L一般角帯商（実幾何）は未完。全新規acceptedはACCEPTANCE.tsvでハッシュ再照合true。失敗した型・projection未登録・simp部分停止はDiagnosticsに保存し、新受理と区別。公式提出なし、Gitは親担当。
