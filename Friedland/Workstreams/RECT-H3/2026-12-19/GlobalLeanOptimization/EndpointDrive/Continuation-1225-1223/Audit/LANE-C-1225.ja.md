# C担当：2026-12-23 12:25～ (P50固定)

## 終了済み固定
第一・第二欠損全域、M18 (5,36,41;93)、(5,5,10;14) は変更せず・再走なし。P49上の8偶幅の真残存を前回実検証し、P50の追加cutはM18のみであるため、残7点の所属再計算は行わない。今回の成果は個別累積cutの追加ではなく、直接smallDeficitの残存入力を減らすこと。公式最終H3Exact全域は未証明。

## 原文論文と最小消費経路
PAPER-CONSUMER.tsv（C-D1,D2,ROW,Z,W7,A5,DUAL,VAR）。V24原PDFのSHA 62cc2b8926c81905e6f73a6e9d20e2b5d079504a39cccad86a96ef0c82669cad、Source.zipのSHA 5ec0549b371e496b3f69171b69ebed100e652fa76ae17002d4a47abf81dc62f9。実本文とTeXを照合。W.6 §6.50,6.52,6.79の小欠損は d=E−L であり、第二帯 s=E−2L ではない。実際のa5 gap5では t=c−L=2、d=3m−6>b−2 (m≥10)。従って紙面の6.50/52/79を適用できない。紙面7.32(1)は適用域に入るが§7.77–7.83の実周期・余剰接方向の同時消去、付録Sの元証人が必要。旧Grouped gate失敗からその証明を推論しない。5.1の伸長仮定c≤b+a−2も成立しない。V.10/V.11の全三軸順の明示整数判定は V24-SLICE-A5.tsv、全7例不成立。これは不可能性証明ではない。
一般s≥3/gap≥6には原d範囲で分ける。d≤b−2では紙面6.52の正確なe_j条件、および6.79の(20)全条件を維持。W.7端数は同じceil行数ならgale_subset2258で成立、行まで短縮するなら新実証人必須。E担当が今回受理した RectangularH3.Gale.grid_of_gale_variable_period1225 に全周期GaleDirectの実証人を供給すれば可変行数の合成が成立する。整数容量exact1140は合格済み。残る数学入力は §6.93の同じ原対上の自由切断とスペクトルopen、§6.94全subset rank、§6.98跨ぎ番号と共有行の実単射、または同等の直接証人。d>b−2では第7.12(二)/7.18/7.32等の実適用を別に評価し、その条件を落とさない。7.12(ii): a≥11,E≤3b または a=9,10,b≥198,E≤3b。局所共有商の許容微分と実接触矛盾の消費が未供給な枝を明示し、全域を受理扱いしない。a5 gap≥6に7.18の5d≤4b+8が成立する部分は既存祖先との照合が先であり、未検証域に外挿しない。本担当はEの可変周期消費を重複実装しない。

## 新規の共通実証拠経路
Stage/DualMaskedRoleTransport1225.lean の RectangularH3.MaskedPeriod1140.dual_mask_role_transport1225 は、B/Cの二maskへの4所属fiberのcard一致だけで実全射を移送する。正確な型：
{a b c r : Nat} (S T S' T' : Finset (Fin r))
(hcard : ∀ f : Bool × Bool,
  Fintype.card {p : Fin r // maskRole S' T' p = f} =
  Fintype.card {p : Fin r // maskRole S T p = f})
(hw : ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin b→ℂ, ∃ z : Fin r→Fin c→ℂ,
  Function.Surjective (tangentMatrix x (liftMask T y) (liftMask S z)).mulVec) :
∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin b→ℂ, ∃ z : Fin r→Fin c→ℂ,
  Function.Surjective (tangentMatrix x (liftMask T' y) (liftMask S' z)).mulVec
四roleのfiber equivalenceを原ラベルの置換にして、合格済み move_dual_masked_period1140 を実消費。全ブロックの同一raw chartは合格済み grid_of_dual_masked_period1140 をそのまま使用し、別々の存在証人を貼り合わせない。受理されたGF2 literal row左逆→整数リフト→複素数原mask→共通非零条件→実接行列の全射が最終出口。数値行列の再現だけではない。
新規 DualMaskedPadding1225.lean は同じ二mask形状でr→r+kへゼロ標点を足す。外側因子と速度をゼロにしてFin.sum_univ_addで旧全射へ帰着する。M13でM10の175行モデルを実消費するためのみ実装。受理状況は後段。
実証人の数値生成は hill.py (実rank最大化、最終左逆の全行積を厳密bit XORで確認) / search-distinct.py。検証器 FastBinary は旧受理を利用。第4版・統合稿・V24・固定Mathlibを変更しない。

## 具体的な必要行の削減
- M10 (5,20,25;53): B幅 5×4, C深さ 9+9+7, Bmark 13,14,13,13、各cell数 [[5,5,3],[4,4,6],[5,5,3],[5,5,3]]。4局所型 175+175+225+225=800必要行。直接2500行との差1700。
- M12 (5,24,29;63): 幅8×3, 深さ7×4+1, q=21、3行ともl=5,5,5,5,1。局所型280+40=320必要行。直接3480との差3160。途中候補深さ8（320行）を未起動で撤回し、600→320へ改善。すでに受理済み行の再試験なし。
- M13 (5,26,31;68): B幅1+5×5、C深さ3+7×4、Bmark3,13×5、Cmark8,15×4、特別B行l=3,0,0,0,0、通常行l=1,3,3,3,3。局所型15+35+75+175=300行。最後175行はM10とw,d,q,n,l同一、15標点のゼロ追加輸送で再利用、新125行。直接4030との差3905新規行。旧175を再走しない。
- M15 (5,30,35;78): B幅5×6, C深さ11×3+2, q=13、全B行l=4,4,4,1。局所型275+50=325必要行。直接5250との差4925。
四点の直接行の合計15260に対し新局所1570行、13690直接行を不要化する計画。ただしこれは実際に各最終GridSpanが受理されたときにのみ確定効果である。幾何輸送と証明書型の費用は別。各新型のJSON+検索ログを保存、GF2全行積再現済み、Lean/K合格はreceiptで別記する。
残3候補 RemainingA5.tsv: M11 385、M16 900、M21 910の算術配分候補のみ。新rank検索・Lean投入なし。これらを全称解決とは呼ばない。

## 12:46確定の無条件出口（累積根はP50固定）
- RectangularH3.FiveM10Plan1225.grid_5_20_25_1225 : GridSpan 5 20 25 53。Stage/FiveM10Grid1225.lean/.olean SHA8e7f48850a7acff1d16b0d9b159f800043b2b536f69dfdb7d84e68d8d4211635。strict2.193s/2574716KiB、audit2.063s/2555716、K5.746s/2261256。標準3公理。RectangularH3.Backwards107.valid_fiveM10_1225 : Valid fiveM10Hit1225、hit=(a,b,c)=(5,20,25)、Stage/FiveM10Valid1225.olean SHA61f958b849b7db0af9f90a2510c11665be9bd5bdb139fba22e5d377445befd32、strict2.318s/2791308、audit2.007s/2770008、K6.340s/2464864。
- RectangularH3.FiveM12Plan1225.grid_5_24_29_1225 : GridSpan 5 24 29 63。Stage/FiveM12Grid1225.lean/.olean SHA33b5a2085636e46eb8c7292c6cd72d35d85a5af6db920cf6f1b4099cfeb025b9。strict1.805s/2570712KiB、audit1.873s/2551516、K5.855s/2257036。標準3公理。RectangularH3.Backwards107.valid_fiveM12_1225 : Valid fiveM12Hit1225、hit=(a,b,c)=(5,24,29)、Stage/FiveM12Valid1225.olean SHA2784889122676bdc5ff85368e2ea4e74ad460134c15fad24cf9f5229230cbfa8、strict2.014s/2788044、audit2.460s/2767920、K6.694s/2462660。
- 両点を実際の全射から証明した。直接5980物理行→1120局所実行rank必要行、4860直接行を省略（共通輸送・型確定の追加費用は別）。両方を真P49で確認済み、P50のM18単一点切断とは異なる。P50公式根へ逐次cutしない方針。M10 Planの最初二回の依存型simp不一致、三回目のrecursion depthは型・実装障害、最終明示fin_cases枝の型一致で同じ全800行を再検査せず受理。Plan strict5.043s/2980300KiB、K8.293s/2642108。
- ここまでの受理2点以外のa5 gap5：m11,13,15,16,21。M13/M15は上記実数値証拠＋部分検証に留まり、残存のGridSpanを受理と呼ばない。第一・第二欠損、M18、510は凍結。

## 実2点を一つの直接small-deficit消費器へ（12:47:39受理）
Stage/FiveGap5PartialConsumer1225.lean/.olean SHA18369207528e70f9ad327b6761c33a8825e0ee8571507ae11f11661be2f4dce0、strict2.177s/2795084KiB、audit2.353s/2771324、独立K6.015s/2467416、標準3公理。待機18.762s、外部lock0.005s、hold10.671s。未実証4点版は未起動で撤回・Pendingへ保存し、実受理2点だけを消費する。
RectangularH3.Backwards107.grid_five_gap5_partial_family1225 {m : ℕ} (hm : m=10 ∨ m=12) : GridSpan 5 (2*m) (2*m+5) (5*m+3)
RectangularH3.Backwards107.fiveGap5PartialHit1225 : Scope := fun a b c => fiveM10Hit1225 a b c ∨ fiveM12Hit1225 a b c
RectangularH3.Backwards107.valid_five_gap5_partial1225 : Valid fiveGap5PartialHit1225
RectangularH3.Backwards107.small_deficit_leaf_without_five_partial_iff1225 (Q : Scope) :
  (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b → GridSpan a b c (expected a b c)) ↔
  (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b → ¬fiveGap5PartialHit1225 a b c → GridSpan a b c (expected a b c))
二つの実GridSpanとValidを直接消費。ScopeとRankTopGuard・祖先Cap維持。親担当の既受理DirectUnboundedInputs0711/ScopeRankTopGuard0711/最新P50 native leafで消費する。BAND除外との併用はQを元のQかつ¬band91Hit0013とする。これはC担当からの新累積公式同値ではなく、最終残存小欠損入力の証明済み縮約である。公式根更新は親担当の実最終合成を待つ。

## 12:49時点の未完を固定
- M13: 新125行（15+35+75）の全3型の実mask付き全射 witness がstrict/audit/K受理（Stage/M13W1D3Q3N8L3Witness1225: 0b18c41691e45a8598fe781c0b9e68f51d33dde43de00f24dbe58950b937ec49、M13W1D7Q3N15L0Witness1225: 64fbf20bb2441e8b355b4de23d5e64267bfdf71748e19c7333458a2399a9527f、M13W5D3Q13N8L1Witness1225: 58bc98c21cce9b6b4515f5f9d39f02608c7cebd6e20dc30acb255e3fe767dc25）。残るのは旧M10・175型を15標点追加で実消費する pad_canonical_dual1225、FiveM13Plan1225、無条件Grid、Valid。これらは未受理、原ticketを保持。175行の再走不要。
- M15: 275+50=325必要行、全2型の実mask付き全射、Planとも受理。大d11の物理witness SHA d33b8e70c6576bf5d5433c400710cc1807aab338a9a1b2b4927d97762aba5c3d、小d2 SHA bc2fabd7d0ea31c69bb1d65da1f03dc0a96dff8bcdf8089f4f2e7ff3992d4d1d（12:49:00.283受理）、Plan SHA12196885abfa8ede178e71eebd0a3178a31e961e9b198be7aeee5dfa2e92a6cb。残 FiveM15Grid1225 と FiveM15Valid1225 の正確な最終消費ticketのみ。12:49の確定ではGrid/Valid未受理であり、公式除外としない。既受理325行を再走しない。
- M11/M16/M21：算術group割当385/900/910行のみ、実rank探索・Lean未着手。一般s≥3/gap≥6未証明、PAPER-CONSUMERのC-ROW/C-Z/C-VARの実hGを次回必要領域に供給する。
- 合格41四組・205artifactのSHA実照合、RECEIPTS.tsv、REPLAY-INPUTS.tsv、METRICS.tsv、EVENTS.jsonl、RESULT-STATE.txt。12:49以後新投入なし、実行待ちticketは原証拠を保持。親に保存・直接公式葉統合を委ねる。公式提出・PRなし。

合格分の純strict/audit/K合計（再試行含まず） (152.855, 82.327, 308.159) 秒。queue待機イベント和 14401.052 秒、lock保持和 549.27 秒。queueイベント和は壁時計ではない。最大strict RSS 3109016 KiB。M10/M12の既受理結果と二点直接消費は確定。
