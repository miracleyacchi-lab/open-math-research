# E: a4 paired-only 17:16
P50 = scopeAfterFiveM181140、Q = ScopeRankTopGuard0711 P50。元b<10、広幅通常（c15/c17含む）、先行原受理物は固定。既往1630の11受理、復元原SHA物の再検査なし。
公式目標は
  (hs : Strict 4 b c) (hp : scopeAfterFiveM181140 4 b c)
  (hb : 10 ≤ b) (hP : Four.V24.Paired1225 b c) :
  GridSpan 4 b c (expected 4 b c)
と two Q iff の実消費。今回は未完成、公式cutなし。

## 今回の無仮定実証人（元paired算術の条件下）
§6.18–20 の実重根補間は終了。RootRoster-r2/FourPairedRootRoster1630、FactorEval-r2、ScaleTail-r1、FactorTests-r1 の実L/B/R像・重複ラベル、中央単根と右Wの実依存ラベル、LeftData-r1(q≥2)/RightData-r2(q=1)の同じロスターと末尾δ制限、FullTests/CovNonzero-r2/OriginalChain、ActualInterpolation-r1、V24Actual-r2を実消費。
特に paired_v24_actual_interpolation1716 は b=k+D+1、0<δ≤D、D+3≤k,l、l<b+D、kl=(b+D)(D+2)+δ、2δ+l≤3D+3 から同じ非零・単射 t : Fin(b+D−δ)→ℂ、sel:Fin δ↪Fin(b+D−δ)、通常ζと追加ξ、末尾制限単射を作り、全D+2区間の通常/追加検査と最後列の追加検査から全X₀の零を返す。q=1/ q≥2とも外部の像仮定を残さない。
paired_v24_finite_checks1716 は実有限列 Fin k と共通元ロスター、W_j=q+1/q+2、ΣW≤b、追加ξは同じ t(sel s)、最後のFin(k−1)列を消費する。
§6.21 paired_short_mark_budget1716, paired_predecessor_roster1716, paired_native_marks1716 は幅N_jから実N_j−1短縮を行い、δの不足はD個の短縮内で賄う。同じ b−δ 座標における元row/mark/pre、通常YとD個の非零重量、元momentを実供給。paired_predecessor_map1716 は同じ有限x・元momentで先行行から実P2目標を供給。paired_long_mark_poly1716 と paired_short_mark_poly1716 は原係数の有限A0または短幅x=0での恒等式を供給。
§6.22 paired_adjusted_mark1716 は原donor重量を消した相方用の同一 pairedY 核と同傾き除算禁止を証明。paired_partner_maps1716 は元P1/P2を保持したうえで相方軸上に目標第1印、P1 y_i+ρ tailを同一写像で設定。
§6.24 paired_reverse_decomposition1716 は αP1|ker P2 の真の全射を仮定した際に実B0補元を構成、P2*S=0、αP1*S=I、原B0/Q0読戻しを保証。この全射そのものは未供給。

## 残義務（次の実装入口）
1. §6.21–22 前進方向の実rank。ShortBudget/NativeMarks/V24Actual/FiniteChecksの同一t,Y,wを使い、P1初期二通常行と各markの非定数係数、P2の初期imageを保持した相反係数目標、短幅polyを実構成。A0の共通分母を払った係数rank（A0→∞での通常行）、ε順序で先行mark差分消滅、ρ末尾、η相方差分の同じ有限実非零小行列式。原式 paired_monomial_reciprocal_action1550、paired_cross_first_order1550、paired_partner_maps1716、paired_adjusted_mark1716 を消費。単純根経路へ戻さない。現時点では初期/先行/各rankの有限計算の鎖が未成立。
2. §6.23–24 逆rankの実入力。既受理の逆側算術 n*d'≥K*L'+δ, a0≤..., 既受理の ordinary schedule を正確に使用し、rank a0 の同一 P2 因子化上で通常 K L' rankと第2通常n行rankを同時に供給。各評価で n−1≥2(D+1) を使う D+1 等軸対と差商の非定数性から通常残りd'−1行を mod im P2 で独立にする実証人。追加 δ 独立列と α_s 独立、(α_s P1)|ker P2 の全射は同一rawで成立させる。最後のB0/partner軸は paired_reverse_decomposition1716 消費。固定B0内の摂動とdonor実補正は既受理 pencilCorrection_kernel1225, pencilCorrection_fixed1225, pencilCorrection_map1225 を再利用（γ_s を変数、0で元ベクトルを非零倍）。元Q0への純積枠 generic_pencil_real_pair_frame_roster1302 を再利用。原paired frameを一度だけ増設。
3. 両方向の実rankは同一制約付きraw（同じdonor/partner slope、原B0とbs、同一P1/P2）で非零積を取る。独立のP1/P2存在を貼り合わせない。実投影 tangent rank/first-order rankへ戻し、tangent_affine_grid1520 で GridSpan、two Q iffに実供給。
論文V24 §6.18–24は移行取得PDFから再照合（V24-HASHES.tsv）。他枝追加/旧受理の再検証/公式cutなし。V24-SECTIONS-6.18-24.txt は参照抽出。計算制約・旧原本・共有lock維持。

P2Initial-r1: paired_predecessor_keep_initial1716 全受理。任意の同じ有限xについて前駆行係数が全射なら、元のPinitの全非前駆行を厳密保持し、各実marked reciprocal係数を同じP2で指定する。前進実rankではこの定理を使用し、零初期P2の補助定理だけで済ませない。

PairFrame-r1 (paired_pair_frame_injective1716): 数学項の elaboration は完了し3標準公理のみだが warningAsError の未使用simp引数2個により strict exit1、K未起動。PairFrame-r2 は未投入の最小修正版（同2個の除去のみ）。次回に必要なら1回のみ正規投入。受理に数えない。

最終受理 25対、純strict/audit/K [63.208, 46.461, 56.869]s、peak RSS [3283480, 3228512, 2881200]KiB。guard待機はMETRICSで別。新無条件GridSpan=0、公式cut=0。停止時点STATES.tsv参照。
