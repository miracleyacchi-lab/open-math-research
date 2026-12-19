# 外部AI実装キット・第4版は固定

`ROUTE-13.ja.md` が全13欄の入口・出口と残り義務。**定理型は同封の `src/*.lean` が正本**。`SOURCE-PINS.tsv` に出典とSHA-256、`BUILD-ORDER.txt` に非パッケージimport、`PACKAGE-IMPORTS.txt` にパッケージ境界を収録した。紙面は `paper/Integrated/` と `paper/original/`。異なる版の引用先は同一と仮定しない。先行補題全文や同一点入力が不足する枝は D のままにし、自己完結済みとは扱わない。

| 実装単位 | 正確な入口と出口 | 独立性、難度、完了条件 |
|---|---|---|
| G29 Block01 (C) | `G29-BLOCK/README.ja.md`。固定 (25,47,75;608) の class (0,1) の縮約minorを**同じ整数raw**のliteral block全射へ輸送。次の単位で全38 classの `hr` とowner・正の重み・supportを `wide_grid_of_shared_block_recipes` へ渡す。 | 高。小RREF、有限証明書、literal行添字同型、整数→複素、全射を分ける。1 class、全38、固定GridSpan、一般族の検証を別にする。 |
| Upper47 MARKED Nonself12 (C) | `UPPER47-FINITE` の29×8、上8行det≡638 (mod 1009)。目標 `RectangularH3.External.Upper47.upper47_marked_25_nonself12_full : LinearMap.ker upper47Marked25Nonself12.mulVecLin = ⊥`。 | 小〜中。左逆8×8の64個の合同式をカーネルで検査し上8行の選択と合成。これは実MARKED全体ではない。 |
| Outer Near Rounding (B) | `EARLY-OUTER/Outer-near-actual-receiver.md` の `outer_near5_8_rounding`。`OUTER-FRAME` の実receiverは後工程。 | 小。`Nat.mul_le_mul` と `omega` による算術1宣言。これを格子出口と呼ばない。 |
| Outer FourOwner Physical (C/D) | 同文書の `outer_near5_8_grid`。full先i+1、partial先i+3、同一owner・同一受信先で補正(D−uA₁)Pの左関係なし。 | 高。前タスクと既存実frameに依存。i+2のhelper、遠側構成へ置換しない。 |
| Early Gap2 (C/D) | `EARLY-OUTER/Early-actual-second-gap.md` の `GridSpan 11 17 28 97`。`EARLY-GAP` は既存の端点アダプタ。独立Python再生はnormalized residual 63×61でrank61。 | 中〜高。実列→残差→同じ標点の全射まで。既存の数値証明書を再生成しない。一般奇対角・gap全域とは別。 |
| LowDeficit endpoints (C/D) | `LOWD-PLATEAU` の `NeedEndpoints` はL+1<eから。`live_iff` により実 `Strict` とdeficitを供給。e≤2bのWIDTHFREE_SECONDと2b<e≤3bのTHIRD/HIGHERは別。 | 高。L+6までを使う際は同じ実出口と別の監査証拠を提出。末尾が別なら `NeedWitnesses` のc≤d≤liveHiを使い、上へ投影しない。 |
| FirstAxes SIX_ONE (C/D) | `FIRST-SIX` と `SIX_ONE.md`。a=6、b≥27、L<c、E=2b+1。OR=BW、第三腕の核、共通receiver、owner核、factor、hactualを `grid_of_common_receiver_reduction` の順に供給。 | 高。共通openを再証明せず、正規化から同じ物理列へ戻す。a≤12全域ではない。 |
| Large dispatch (B) と実幾何 (D) | `paper/Integrated/Large/PROOF.md` `A–C。a≥1000、次にb≥4aかつ3(c−L)≤b、次にb≥b₀、それ以外の4帯。b₀=400a (a<100)、100a (100≤a)。元のFIRST_1000等と訂正Fourierを同封。 | dispatch 小、幾何 高。同名異版のPencil/Aspect/Flag/Mixedの依存未照合を残す。aL/qを使い旧ab/qは除外。整数割当を実標点の証拠としない。 |

狭幅・全幅配送・CORE_FANS・BRAID・PROJECTIVE・Elevenの進行中の単位は外部側で再実装しない。DをEに移すには原証明上の具体的な論理欠落が必要。履歴上の証明書と無条件出口は別。

## 検証手順

- Lean `leanprover/lean4:v4.33.1`、mathlib `0df444a360eaa60ab8c11dca51a86af692955474`、formal_conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。AIには該当カプセルと紙面を渡す。検証端末は固定版依存を取得してから `cd G29-BLOCK; lake exe cache get; bash ../replay-capsule.sh BUILD-ORDER.txt VendorUnit`。
- 新規ファイルに `#check @既存定理`、`#print axioms 新規定理`。`lean -j1 -M3350 -DwarningAsError=true` と `leanchecker -v VendorUnit` を別に実行。許容公理はpropext、Classical.choice、Quot.soundのみ。sorry、admit、追加公理、native_decide、未検証の外部ソルバ、問題の仮定・量化変更を禁止。
- 返却物は最小Leanソース、完全修飾出口、全仮定の供給元、source pin、strict/independent実測、未合格なら具体的不足とエラー。研究環境の合格は公式512KiB・依存1200秒・proof1800秒・importとメモリの適合を保証しない。公式提出しない。
