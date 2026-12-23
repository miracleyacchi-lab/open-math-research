# 長方形H3 2026-12-23 15:20開始分 最終研究報告
基準 commit ae8c81b7d26c304a5c043971b1758b1c70380619 / tree b3c8f2a2524218d95c5d54f2062a8032e4053fcf。research/rect-h3-global-lean-plan-20261219 のみ。第4版・統合稿・V24・既受理原本固定。V24 PDF 62cc2b8926c81905e6f73a6e9d20e2b5d079504a39cccad86a96ef0c82669cad、Source ZIP 5ec0549b371e496b3f69171b69ebed100e652fa76ae17002d4a47abf81dc62f9 を照合。公式提出/PRなし。
P50 = RectangularH3.Backwards107.official_after_fiveM18_1140 : H3Exact ↔ Ends scopeAfterFiveM181140。
原source eca4ad903998b8defe179a3e533cbb3e2eb696a119eb36e4ffc25785f2176bc1 / object 6fb85dc897c87b93314993f38795783a0b9392ca656f94327aef2c5ca1b38ef4。原閉包6875 main/11715 companions、113cut維持。公式cut増分0、H3Exact最終無条件証明は未完。新singleton/live再調査なし、公式Scopeの変更なし。
Lean4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit22s、独立17s、単一共有lock、MemAvailable4450000 KiB、propext/Classical.choice/Quot.sound のみ。既受理物を再走せず、オブジェクト・入力ハッシュを確認。新規受理数は達成率ではない。

## 実証明から最終入力まで
* E: 原scheduleと幾何消費を分離、同一SideRaw・実root roster・両面Y/P・marked rowから ordinary_even_grid1442、ordinary_odd_grid1442、さらに four_long_ordinary_grid1520、P50上の four_p50_ordinary_grid1520 を厳格・独立受理。 pairedは別。
* C: 原§6.79の半余り strict_half_remainder_grid1338 と valid_half_remainder1520、small_deficit_leaf_without_half_remainder_iff1520。旧BAND91/7点を維持。個別例ではなく条件明示の一般領域。
* F: 元の固定marked prefixのdim・最大rank・tailの残りを明示basisの型固定で受理し、同じmarked rawに対する実Y/w/ζ/P、実選択行rank、kernel dim・generic tailを underfill_generic_tail1520 で消費。prior fully killed partnerと同時の重み、filled/aligned、元Eq24の全plane読み戻しは未完。
* A: central長門の aligned original ordinary＋primaryDiff の同じ配置、原(77) N/W、Out、元Ui/Pg/Fi/Next、実物理の第三商・原primaryの型が受理。全受信先と非整除・箱の全称は未完。
* B: 正規化した同じ実Γ/Fのsupport動き、actual curve、λ first jet density、Plücker first jet、原(33)→共有費用の条件消費を受理。原record全方向支配性、実Schubert、(48)(49)(50)の同じZ、hP/hUは未完。
* D: 真topでのrank-jump葉同値、actual early/firstAxes上界の実算術。P50原 rank_step_recovery_p50_1520 はstrict/auditのみ（K17秒停止）。(6,7,9;19) V24のmod127原証人の有限証明書、受理済行のみを部分として扱う。
* 最終6無限葉: direct_unbounded_refined_iff1520 (Q : Scope) : DirectUnboundedInputs0711 Q ↔ DirectUnboundedRefined1520 Q。元Qに対し既受理early、BAND91、五gap7点、半余りを実消費。初回K起動停止後、同じsource/object/strict/audit SHAを変えず、厳格のfirst providerをhardlink選択してK3.132秒/2634848KiBで受理。有限側は既受理 direct_finite_mixed_iff_collision_residual1442 P50。最終公式同値の全同一環境実合成と残り6+3全称入力は未完。

## 正確な目標型・残存
Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)。
Q := ScopeRankTopGuard0711 scopeAfterFiveM181140。
DirectUnboundedRefined1520 Q の6項と DirectFiniteMixedCollisionResidual1442 scopeAfterFiveM181140 の3箱を、受理済同値を用いて正準P50に供給。真top・rank-window・祖先Cap固定。各葉の最新依存と未供給入力は Audit/RESIDUAL-1520.ja.md、Audit/LANE-A～F、OfficialReplay/NEXT.ja.md、実ソースを参照。hHalf/hP/hU/hOtherの未供給4入力を正確に保持。613万等の旧候補件数を現行残存数とはしない。
追加受理：Cの隣接余裕を含む strict_even_two_row_slack_grid1520 は同じ全色実配置で s*(2*m+1)≤L+2*s、2*expected≤(2*m+1)*(expected−c) を許す一般無条件GridSpan。半余り等号枝より広い十分条件。正確な型はLANE-C・Verifiedを参照。Fの元ceilからの original_marked_tail_budget1520 も受理。両者を公式cut増分には数えない。
中央A追加：RectangularH3.X2.x2_long_aligned_marked_H01520 の原同一Ui/Pg・Fi/Next/Out/Fj、原(77) N、marked jの実kernel、同じ削除した第三方向を供給し、H0 rank=primary+secondary card、B'像次元=min(K,dim Lq−dim Sj) を同一存在証人に受理。source ea8d9ac4bf25a6a946851ef3d69b96b458abe4b75fdb1e56ffa1b1ec5578bf1f object1925a0d8f0adf424b856126a436b47c60621adbd5cbe4f6c8bf33c6583b18e66、strict5.474s RSS3325792KiB、audit2.417s RSS3236128、K5.082s RSS2911256、標準3公理。全receiver raw slot, secondary stripe の Sj 次元、Hall, starless と非整列は別。中央全域GridSpanではない。
E追加：FourQWidePaired1520 の four_q_early_wide_iff_paired1520 と four_q_deficit_wide_iff_paired1520 を真Q=ScopeRankTopGuard0711 P50 上、a=4,b≥10、c≤L+4 又は E≤3b の原条件のまま Paired1225 の追加仮定のみに縮約する両方向同値として実受理。独立K16.469s/2895332KiB。非paired枝は既存GridSpanを実消費、b<10既存は別の真top定理で固定。全a4完了とはしない。
D停止時：V24 (6,7,9;19) mod127 原実接行列 packed右逆積378/378、Q mask378/378、W mask400/418 独立受理。残W18(400–417)→全称合成・元GridSpan→WidthSixAllTwo1520 ray/Valid→元Q消費。新規GridSpanではない。P50 hrec strict/auditのみ維持。追加検証の投入は15:45停止、最後の起動済票が15:45:19受理、再走なし。
Distinct sealed paired module receipts 79 (includes diagnostic and exact replay, not proof percentage)
strict: sum 297.834s; peak 3325792 KiB
audit: sum 169.966s; peak 3236128 KiB
kernel: sum 557.715s; peak 2911256 KiB
dispatcher results {'not-accepted': 73, 'invalid-ticket': 7, 'accepted': 78, 'already-accepted': 1}
hold event sum 1410.979s, external wait event sum 3.703s (not wall clock)
first to last dispatched/result wall 1449.083s
new optional pending tickets withdrawn 3
