# 担当D 1015継続（実P40）
基準: RectangularH3.Backwards107.official_after_four_first_excess0933 : H3Exact ↔ Ends scopeAfterFourFirstExcess0933。scopeAfterFourFirstExcess0933 := afterHit scopeAfterFive8120853 fourFirstExcessHit0933。旧P39/P37定理・証拠固定、direct Lean/Git操作なし。単一dispatcherのみ。

## 実装済み・検証キュー
- P40EarlyAncestors1015: 実P40→P39,P24,P26,P22,P3,P29の全祖先を同じ座標で投影。P40を仮定した正規Scopeの消費。新規cutでない。
- P40EvenT5Width1015 と P40OddT5Width1015: 両parityの既受理geometryを別々に実消費、P40のc=L+5,a≥7は b<6a²。outer 25≤a≤47,400a≤b の第五対角もparity別で空。旧巨大両偶奇unionは再試行しない。
- P40OddFourthBudget1015: 奇a≥25・奇b・c=L+4 の実P3 (PureNumericRoster) 除外を実P40へ供給、b/2<100*(a/2) ∨ b<2a²、奇a≥49ならb<2a²。旧OddFourthOriginalBudget0933を直接消費、P37 helperとの不要合併を避ける。
- EarlyThreeWidthP220933, P39OuterEarly0933, P39SeamShape0933, P39LongGapPartition0933, OddFourthOriginalBudget0933, P39OddSevenT5FirstAxes0933は前周期末に paired 確認。再検証しない。P40→P39祖先から数学的含意はそのまま維持。単一P40 consumerの実検証は別途。
- a=7の EarlySevenThreeWidth0933 は前周期のimport OOM。最小scope-only再生を親が進行中であり、同じ巨大EarlyShortScope再走はしない。19 seamは候補のみでlive19ではない。
- 旧smallWide真rank-top長第三辺は p39_long_side_gap_partition0933/p39_small_wide_gap_partition0933 受理。最小 t の厳密下側と等号G9の排除、3≤t≤12 まで。非等号の一般幾何は未証明。
- V24 §5.1/5.8 再読: c≤L幅帰納で旧Sを辺特殊化に仮定するのは不可。新角/帯商の非零小行列の証人を全rawへ戻し旧Sとの積で共通点を選ぶ。次数不足1の5.5–5.7では対応高低、確保辺、旧i,l商を保つω、共通分母の非零一次成分が未形式化。§6.81,6.58を全称Lean済みとしない。

## 可変正対角 t≥6 の具体的候補（t=c−L、G9最小contact gapとは別）
a≥7, p∈{0,1}, b=2m+p, c=b+a−2+t, m≥a*t*(2a−4+t)+4a²。
- VariableActiveRank1015: exact expected = a*m+ceil(a*(2p+t)/4) を既受理 early_rounding_exact0058 の正分母/狭義不等式から供給。
- VariableActiveBudget1015: t≤2a−4、owner u_i, ρ, exact rank, 幅上界2d≤t+2、元のhSizeとhPayを受けて actual activePermutationHit0338。T=a−2+t−d_prev, (D+1)+2≤T, (D+1)(u_i+T−1)+U*T≤7a²≤2m でSlot、hXは整数の (m)*(D+d_prev−t) と (U−p)*T に帰着。共通証明器は最終consumerへ実使用予定。
- VariableActiveZero1015: 2p+t=4s、u_i=s全て、shift3、t≤2a−6のみ（a7・奇b・t6にも該当）。
- VariableActiveOne1015: 2p+t=4s+1、q=ceil(a/4)、u=s−1+EvenT5.U(a,q)、shift2q+1。t≤2a−12。
- VariableActiveTwo1015: 2p+t=4s+2、u=s+1_{i even}、shift3。t≤2a−12。cyclic seamも最低1高隣接。
- VariableActiveThree1015: 2p+t=4s+3、q=floor(a/4)、u=s+2−EvenT5.U(a,q)、inverse shift2q−1。t≤2a−12。
これら4枝の同一実ロスター→GridSpanの消費を実装済み。未検証を新規合格としない。いずれも旧Active hitの供給であり新cutとは区別。largeFirst/outerの幅無限を削る一部だが、全t・全c・全葉閉鎖ではない。firstAxes7–12非early/非smallDeficitでは上記有限幅分枝に実適用する場合のみ消費。中央、HIGHER条件外、smallWide非等号の一般接空間は残る。

## 10:27 追加の最短実経路
4剰余consumerには `variable_active_*_hit_of_rank1015` も実装：m≥4a² と真expected=a*m+ceil(a*(2p+t)/4) を直接受ける（粗い十分幅を強制しない）。`OuterVariableRank1015` は25≤a≤47,400a≤b,6≤t≤8で m≥4a² と exact-rank の2入力を直接導く候補。D≥800a>784a≥a*t*(2a−4+t) から丸め条件へ。これで受理後は外側の第6–8正対角も全幅を消費できる可能性がある。
V24 §7.83の全変数tへ: 現 `grid_of_active_permutation0338`→`PureCanonicalActive2253`→`PurePlanActive2253`→`pure_actual_slot_lists_active2253`→`pure_raw_middle_injective_active2253`→`occupied_middle_distinct98` の hSize `2*w+1≤e` は最下位で `plan.sz u.1≤e` の導出だけに使用。原paperはpacket長を[d+1,min(e,2d+1)]で選択し floor(M/(d+1))*e≥M を使う。実packetサイズ≤eを compilerで供給しこの引数だけ輸送すれば t≤2a−4条件を不要にできる可能性。全既存geometryを再実装しない。未証明は可変packet partition、実PhysicalPacketPlan96の合法性・長さ上界、上記の最終実消費。同じ幾何を二重に作らない。今回は受理優先。

## 10:34 実paired受理
- `RectangularH3.Backwards107.variable_active_rank1015 {a m p t : ℕ} (ha : 7≤a) (hp : p≤1) (ht : 1≤t) (hm : a*t*(2*a-4+t)+4*(a*a)≤m) : expected a (2*m+p) (2*m+p+a-2+t)=a*m+(a*(2*p+t)+3)/4`。strict2.727s/2586888KiB audit2.012/2547992 K4.011/2249704, 標準3公理, source dcba659746ae2dd85770dd01006613f8bfb83519bc0b52359cda73e6ab4415b8 olean5e520f058ffc627f9704e3f991b3b9320d3323adee6659019c8b14f7f2ef7582。
- `variable_active_of_roster1015` 共通実消費、全owner/ρ/積スロット/整数hX・真expected条件の正確な型は同名ソース冒頭。r0 strict6.769s/2854316KiB、最後のhX Nat.cast_subだけ未閉鎖。r1でpush_cast後の正規Nat.cast_subを供給、strict8.114s/2887200 audit2.559s/2770604 K5.003s/2472208、標準3公理、source df766ce262f5e9831fd95de298ce3de2a6ae9b3e1f54a38fc1545e37c1da124b olean96c1db93b3860315396792841e456b5c0e8ab8d5ead6976ef41fe5710eb159df。r0記録Diagnosticsに保管。現時点は一般connectorのみで、4剰余の実u/ρ供給は未検証。
- P42 exact ScopeOnly受理に合わせ `P42EarlyAncestors1015`へ切替。元P40 ancestor ticketは未起動のままDiagnosticsへ退避。`P42SevenEarlyWidth1015`は旧OOMを避けるため3算術定理の精密checked declaration replay＋a7 t1–4の実原祖先消費。未起動。

## 10:36 新しい実無条件一般領域
`RectangularH3.Backwards107.variable_active_zero_grid1015 {a m p t s : ℕ} (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-6) (hs : 2*p+t=4*s) (hm : a*t*(2*a-4+t)+4*(a*a)≤m) : GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t))`。旧Active gateの真実u_i=s・ρ=shift3を供給済み。同ファイル `variable_active_zero_hit_of_rank1015` は m≥4a²、expected=a*m+(a*(2p+t)+3)/4 で直接Hitを返す。strict3.085s/2804080 audit2.499s/2772592 K3.388s/2463604、標準3公理。source571797b361a3775960981b8ee7411ecd27bc94a55bd189fb679a1f48dbc8c45d olean370dbcf128e268a85db861968daa502765b44d46b8b704130f79af6a171a01d2。
新公式cut0（既存ActivePermutation領域）。P42 Scope直接消費未合格、ただし既受理旧Hitの供給は実証明。残3剰余は未起動。OuterVariableZero1015はOuterVariableRankの真exact-rankを消費する最小の無条件地域出口（t=6奇b/t=8偶b）として実装、OuterVariableRank依存待ち。現時点新outer全幅cutとは数えない。

## 10:39追加paired
- OuterVariableRank1015: 25≤a≤47, p≤1, 400a≤2m+p, 6≤t≤8 ⇒ 4a²≤m ∧ expected=a*m+(a*(2p+t)+3)/4。strict2.581s/2595008KiB audit1.868s/2548148 K3.324s/2249868, source7205e94257147d5b4faa3089ad945b899d5c7aebc76ebd9dbe52ed3f194267a8 olean47b343c84c9615a46ab30103695165b4affa4a7cd402b1db5c7f97e504a367c1。
- P42EarlyAncestors1015: ScopeOnly上で実scopeAfterFourFirstExcessShort1015→P39,P24,P26,P22,P3,P29を一つの祖先射影で供給。strict1.719/2570880 audit1.748/2548640 K2.107/2248824, source24f1e39b4439f581946daae6aab7337f7e5717b2fe94df014230b945d78ce8a8 olean030f9020eebb9e92a2911d3d1ee5d13588e4d7d326326308b016f6eb4743b2ff。旧幾何との重複importなし。
- `variable_active_two_grid1015`：a≥7,p≤1,6≤t≤2a−12,2p+t=4s+2, m≥a*t*(2a−4+t)+4a² ⇒ GridSpan a (2m+p) (2m+p+a−2+t) expected。交互ロスターを実供給し同 exact-rank旧Hit版も受理。strict4.657s/2826024 audit2.084s/2771680, K合格, 標準3公理, sourcec5d2e7ae23bf0a5e05bc6ac0ac624fc0ed5ddbcf53f82c4fde09e8312ac30094 olean6709011d75163b7c68c92ac8427a2de2138e79773e2642315d8c66b84732ef29。
- P43VariableZeroScope1015実装：P43RankTopScope1015に旧paired証明項の必要依存のみを既存x2Replayでkernel checked relink、実P43非所属の一般粗幅および真OUTER t6奇/t8偶を同じ旧Active否定へ消費予定。未受理。通常rootとScopeOnlyの重複importなし。新公式cut0のまま。

## 10:42 最終実受理（本周期の成果）
全4剰余の実無条件GridSpan完了。追加2本（先のzero/twoに加える）:
- `RectangularH3.Backwards107.variable_active_three_grid1015 {a m p t s : ℕ} (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12) (hs : 2*p+t=4*s+3) (hm : a*t*(2*a-4+t)+4*(a*a)≤m) : GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t))`、同exact-rank旧Hit供給。strict6.886s/2862980 audit1.935s/2773876 K4.756s/2475304、標準3公理。source ff274b322b72fc69daa9d47bf9e6c3b22a3d1ff8e5b5d969278f8334141b9794 olean a6321cdc6d1dcd177cd7ad85eb59f5c0086d886d795db3405f2feff3371a8ad4。
- `variable_active_one_grid1015` は同条件でhs=2*p+t=4*s+1。同exact-rank旧Hit供給。strict4.280s/2823312 audit2.626s/2772856 K4.276s/2468376、標準3公理。source98e114ce738d68c038ceab6f9d3b89862425ad6c9df8bc737815adf73b12da75 olean a528e098ef3e5794ed1b834e31f7925636890cad80546cd5ec5fe854a1bff45a。
(twoのK3.593s/2466420KiBを補記。)

実P43 `scopeAfterGeneralFirstExcess1015` の旧Active祖先を真に消費する2モジュールも合格。
- P43VariableZeroScope1015 r1: `p43_variable_zero_no_scope1015` はzero実領域と同条件で ¬scopeAfterGeneralFirstExcess1015 a (2*m+p) (2*m+p+a-2+t)。`p43_outer_variable_zero_no_scope1015` の条件25≤a≤47, p≤1, 400a≤2m+p, 6≤t≤8, 2p+t=4s ⇒ 同¬Scope、真Outer t6奇幅/t8偶幅。strict6.786s/2712664 audit2.580s/2552184 K6.140s/2265308、標準3公理、source607088cd67e4ef6dad6af5b80f4885b81069559b498732778ff96428eb169f74 olean82be40fa08ff3c9618c3cb3e12f48daa2d75aa121ce49b444b09101ac9b4dd93。r0はrun_cmd二引数改行parserだけ、2.026s/2565852。
- P43VariableAllScope1015 r1: `RectangularH3.Backwards107.p43_variable_all_no_scope1015 {a m p t : ℕ} (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12) (hm : a*t*(2*a-4+t)+4*(a*a)≤m) : ¬scopeAfterGeneralFirstExcess1015 a (2*m+p) (2*m+p+a-2+t)`。さらに `p43_variable_all_no_scope_of_rank1015` は hm:4*(a*a)≤m と hRank:expected a (2*m+p) (2*m+p+a-2+t)=a*m+(a*(2*p+t)+3)/4 で同じ。全剰余の強い形式。
- `RectangularH3.Backwards107.p43_outer_through_eight_no_scope1015 {a b c : ℕ} (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b) (hc : L a b+6≤c) (hc' : c≤L a b+8) : ¬scopeAfterGeneralFirstExcess1015 a b c`。実OUTERの第6,7,8正対角を全幅・両parity実排除。P43VariableAllScope r1 strict6.589s/2750204 audit1.752s/2555500 K6.109s/2268548、標準3公理。source824612a70882db07aea4aaad5a75e8a5eae72a29754411cf62d107f4de9eaaa1 olean0d6b33dfb66272409ab2e6067197b80f4542ebe5182c4b409c66a717bfe3427a。r0は末尾outerの暗黙mが未確定でomega失敗のみ6.899s/2733184、r1で(m:=m)を明示。
いずれもroot ScopeOnly上で既受理proof termの依存を選択してchecked x2Replay1015。重複巨大通常root importなし、型・値と必要依存を同一登録し厳格/checker再受理したもの。数学的な仮定追加なし。

**公式 cut 増分 D=0**：旧ActivePermutation cutの実証人供給／Scope非所属の強化であり、現根から既除外の範囲を正しく明確化した成果。全13葉やOUTER全域は未閉鎖。第1〜5正対角は旧祖先定理を保持、c≤L早期全域の幅帰納5.1は未証明、t≥9のall outerでは今回のexact rank比較条件外が残る。largeFirst・firstAxes7–12非early・smallWide非等号ではこの新一般近接帯条件外の幾何が未解決。
**次の最短経路**: §7.83のpacket max≤受信幅 e を直接供給するcompilerの小型修正で現2d+1制約を外す。次にc≤Lの角/帯商5.1を共通実配置で実装。既存旧hitの未処理範囲はP43（または後続正準根）に対して ScopeOnly・true-rank-topを使用。旧合格再検証なし。

## 未起動（10:42時点）
P40EvenT5Width1015, P40OddT5Width1015, P40OddFourthBudget1015, P42SevenEarlyWidth1015, OuterVariableZero1015。親の最新rootで旧祖先を効率的に消費するため、未起動ソースを保存する。P40 pure ancestorはP42EarlyAncestorsへ置換し旧ticketをDiagnosticsへ退避済み。OuterVariableZeroは実P43外側全剰余の強い結果で同じ旧Hitが供給されたため優先度を下げ、新cutに数えない。
