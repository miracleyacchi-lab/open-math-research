# 長方形 H3 継続 2026-12-22 19:49 JST
基準 bcd61556979997c12b3eb19b5759c71157bdc03c。研究ブランチ research/rect-h3-global-lean-plan-20261219 のみ。第4版・統合稿・V24・既受理原本は固定。公式提出・PRなし。Lean4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, -j1 -M3350, warningAsError, strict/audit各22秒、独立K17秒、単一ロック、MemAvailable床4450000KiB、標準3公理（propext、Classical.choice、Quot.sound）を維持。H3Exact全域は未完。

## 新規公式除外：FIRSTAXES 1形式
実最新P3=scopeAfterPureNumericRoster1858 を消費し、次を厳格・独立・公理監査で受理した。
RectangularH3.FirstAxis4Local1858.grid_4_4_7_1858 : GridSpan 4 4 7 9
RectangularH3.Backwards107.official_after_first_axis_447_1858 : H3Exact ↔ Ends scopeAfterFirstAxis4471858
P4 := afterHit scopeAfterPureNumericRoster1858 firstAxis447Hit1858、hit(a,b,c) := (a,b,c)=(4,4,7)。
first_axis_447_nonempty_cut1858: Strict 4 4 7 ∧ P3 4 4 7 ∧ Cap P3 4 4 7 ∧ ¬P4 4 4 7。前根で真に残っていた1形式。第2欠損等既切断は固定。a=4全域ではない。
同一112×135法5実接行列の右逆、元標点の読戻し、15群の積・転写検査、標数0移送を全部受理。初回Nontrivial/警告失敗と公式consumerの型失敗は別記録。Grid strict2.774s/K2.974s、公式の空選択再構成 strict2.507s peak3409824KiB/K2.880s peak3051816KiB、同一root object SHA256 46e7f3004cfea864470d78af87ed5d3a75793957376d08c2b22818d84e2c8a92、source a629c5b3b3e9fb27a1c6300dbe7e19cc3b1f073d6e56716657d531dc1a72b340。親6663本体から23研究モジュール追加=6686本体、11715付属は不変。空選択・実binary header再構成で同一SHA確認、別機械の全ツールチェーン再構築ではない。
OfficialReplay/NEW-OFFICIAL-ROOT.lean, FIRSTAXIS447-ACCEPTANCE.tsv, FIRSTAXIS447-NEW-BINARY-HEADERS.tsv, H3-FirstAxis447-1949-ExactDelta.tar.gz.parts.sha256（結合SHA b1434cf938f91aa9e959e27789ad461ba6b5d2aeb213eff4d346d260967830b3。閉包全表・付属表・全証跡収録）。15群を再検証しない。
次の実残存証人 RectangularH3.Backwards107.first_axis_469_p4_live1949 : Strict 4 6 9 ∧ P4 4 6 9 ∧ Cap P4 4 6 9 を両検証受理。R=13。GridSpanは未供給、数値証明書生成は未実施。実列式の疎性で39項積への縮約案を検討。旧a4全域415欠落モジュール復元は停止。

## 純数値ロスター（既切断内の算術判定を短縮、新規公式除外0）
RectangularH3.EarlyTransport46.pure_roster_count_bound1949 : ∀ {a b c r : ℕ}, PureNumericRoster1858 a b c r → 7*r+2*a≤4*(a*b)
同 pure_roster_multiclass_count_bound1949 : roster→2≤h.k→11*r+3*a≤6*(a*b)（各クラスサイズ<a）。
RectangularH3.Backwards107.pure_numeric_roster_le_four_thirds1949 : Strict a b c → pureNumericRosterHit1858 a b c → 3*c≤4*L a b。
同 pure_numeric_roster_multiclass_le_six_fifths1949 : Strict a b c → (h : PureNumericRoster1858 a b c (expected a b c)) → 2≤h.k → 5*c≤6*L a b。
同 pure_roster_single_class_above_six_fifths1949 : Strict a b c → (h : roster) → 6*L<5*c → h.k=1。
pure_numeric_roster_not_projective1949 / pure_numeric_roster_not_upper471949 により当該領域に幾何的出口を追加する必要：既存ロスターでは覆えない。BRAID(26,106,154)は偶数quotaで既被覆の算術候補、追加除外ではない。
RectangularH3.EarlyTransport46.quota_fin_interval_sum1949、quota_capacity_box1949、quota_demand_box1949、quota_fixed_class_feasible_iff1949を両検証受理。固定他クラスの容量K、符号付き需要D、負荷X、残容量C、幅w、余りt>0、Qmax、総量Tの条件から下限lo=max(2*(2*(w+1)-1),ceil(max(D-X,0)/w))（w=0はD≤Xを別検査）、上限up=min(Qmax, floor((C-K)/(w+1))*t)。全K≤C、w=0条件、lo≤up、Σlo≤T≤Σupと存在が厳密同値。固定一クラスの整数割当は頭max(lo0,T-Σtail up)から有限帰納で構成。全クラスの同時割当を独立に合成するものではない。既存roster全仮定を落とさない。実単クラス構造からの構成消費、奇数単クラスSpare帰着は候補・未受理部分を分離し、最終キュー記録を参照。

## 中央X.2（新公式除外0）
RectangularH3.X2.x2_cotype_actual_banks1949、x2_cotype_adapted_target1949、x2_cotype_owner_rank_target1949、x2_cotype_target_intersection1949、x2_cotype_native_pivot_source_open1949、x2_cotype_native_y_open1949、x2_cotype_chart_physical_kernel1949 と実全所有者Y:
x2_cotype_actual_y_witnesses1949 (strict6.042s/K15.679s, object15128eb72eaf694e4d9b90c093ce21702c00ca4e1551da022c5186b5a16c8369)
x2_cotype_generic_guard1949 : frozen raw cotype chart + actual singleton Guard seedの仮定から、同一raw環の Generic (cotypeNativeGuard1444 (WC:=C) star e NB OB MB g p SY SZ Pnext)。元source係数を固定して真のNext/Out/Ownの対象列を供給し、全Y witness、native pivot、source-det、rank-openでの物理核を一体に消費。strict6.220s/K16.035s、標準3公理、object f6febd6fb548dcbd70986e968547243812cb11ad973f64f3d92171acda39b8dc。原(77)の実singletonの旧受理と、新Genericの全入力を同一の原(77)から供給する直接合成は区別。From77 R1–R3型/構文エラー、R4でB/Q/Tの明示インスタンスを追加した候補未起動、Capacity未起動。旧17秒停止の巨大な同一路線は再走せず、実物理核の分割を両検証受理した。
anchorFrame_disjoint1858（元負側ラベルを共有するmass-zero修正）および actual_witness_joint_top1858、actual_witness_top_split1858（有限個の明示された実単射J族に共通する上段ピボットと補商）を両検証受理。全所有者の物理W/H0・Hallは未供給。MassReadの範囲等式は型失敗、元ラベルの定義を独立分割する案。原§8.54中間で追加ラベル空の分枝あり。λ′=1の有理境界3615103/226500<16は数学的候補、Leanの配分供給なし；WP=0なら空ブロックを扱う代替が必要。未使用点・元ラベルを追加しない。
依然 H0 の実nonzero profile（中央長枝/例外含む）と同一整域上全Hall、hGuard0/hD/hDiag/hOff/hLocal/全物理列hReadから同じM,d,Lのh0/hReadを供給しRado、GridSpan、Validへ接続する必要あり。hall_physical_whole_det1858本体は凍結。第4判定の巨大列挙なし。
Audit/X2-COMMON-1949.ja.md、Audit/DECLARATION-TYPES.txt、各Verifiedソースおよびreceiptを参照。

## BAND91（実carry 12/42、終端1/4、新公式除外0）
同一raw91seed1・lag0・ZMod1009・134標点・元共有pair/腕を固定。W0–4既受理を保持。W5–10の実carryを追加受理し、第一区画の24元スライスすべてが零となる真の終端に到達。加えて第二区画のW11リセットは、W0–10のいずれのcarryにも依存しない実支持分離から受理。独立区画の並行設計可能性を実証。
RectangularH3.LowDeficit.BAND.band91_first_block_zero1858
  (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
  (k : Fin 91) (hk : k.val / 24 = 0) : z k = 0
strict2.875s/2680504KiB、audit3.711s/2653328KiB、K6.612s/2349340KiB、標準3公理。source 88949061735988f4ed636fbbb4061d1b80ca409468defe27d298e7e53a1e8e83、object e3597206e14fea4b4bdebd784371af2ae0b87f6535140e2d2588e43823f9fa6f。
RectangularH3.LowDeficit.BAND.band91_window11_actual_carry1858
(z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
(outside : ∀ k : Fin 91, k.val / 24 ≠ 1 → z k = 0) : bandCarry1818 z 26 27 band91W11Post1858。
strict2.004s/2629084KiB、K3.153s/2323540KiB、標準3公理。object e26f87e3330501061726d4273d78095739551f5b128cb10b78719cd28be3237b。元24/25/26標点+実 donor102。同じ既受理支持制約 z を使う。別ブロックの先行carryは不要、逆ANなし。
W0–11の12窓中、第一区画W0–10（1終端）、第二区画初期W11。残W12–41の30窓、終端3件。次W12 donor103 active26+fresh27/28、別区画W22/W33初期の有限証明書は数値/source候補。元W41は17列（rank17）と24実行、Fin0。BAND91全91のゼロおよびGridSpan 13 13 91 134、公式cutは未達。新P4残存性 band91_live_after_first_axis_4471949 : Strict 13 13 91 ∧ P4 13 13 91 ∧ Cap P4 13 13 91 受理（初回missing importのみを修復）。旧BAND95は再検証しない。
Audit/BAND91-INDEPENDENT-RESETS.ja.md、Audit/BAND91-CARRY-STATUS.ja.md、各実carry/terminalのソース・receiptを参照。全4区画の零性が揃ってから既受理 band91_grid_of_four_coeff_blocks1858 を消費する。

## 全域と停止した作業
13葉はAudit/RESIDUAL-13-LATEST.ja.mdの正準定義に従う。全葉閉鎖0。新公式cutはFIRSTAXES singleton 1形式のみ。純数値ロスター必要十分固定列判定と必要境界は既切断の内部/補集合の分類、中央Generic、BANDの第一区画は部分的な実入力供給であり、H3Exact全域完成ではない。P37/P38復元、G9wide、CENTERED固定点、旧BAND95、D2第二欠損、既受理圧縮・旧HIGHER再走、一定M=Qケースの無駄な新cut、逆AN、巨大中央第四判定列挙を停止。残る原証明と13葉の無条件出口を次回も最優先。

## 実測・状態確定
Sealed paired receipts: 156
strict total successful 508.608 s, peak 3427976 KiB
audit total successful 327.672 s, peak 3369552 KiB
kernel total successful 740.156 s, peak 3054068 KiB
Dispatcher log event counts: {'accepted': 157, 'dispatched': 182, 'invalid-ticket': 1, 'not-accepted': 25}
Ticket statuses: {'not-accepted': 25, 'accepted': 157, 'not-dispatched': 6}
Guard holds, all dispatched 1772.159 s; guard pre-entry waits 4.261 s (not wall elapsed)
First/last recorded event elapsed 1808.889 s

Fresh P4を再生した重複1イベントは、distinct156に加えない。停止は終端受理後。SingleRosterFromIntervals r3は終端直後に一回型失敗（未合格）。追加の候補は未起動。
