# 長方形H3：第4版を保ったまま最終出口から再最適化
2026-12-20 JST。既存の合格を減らさず、研究枝に追記する。公式提出・reduction作成・担当変更なし。

## 根と実際の優先順位

公式根は `OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3`。上端は厳密不等号、マークを先に選び、その後任意の複素テンソルへの速度を量化する。元の格子・半径・階数は変えない。研究根は `H3Exact` と `Backwards107`。子への実装経路は `reference_h3_iff_child_slim136` → `literal_child_iff_paperRows`。子の `H2` はこのH3の既受理除外後の子で、別問題の長方形H2とは異なる。狭幅3欄は `actual_narrow_middle_endpoint` に既に入る。それ以外の10欄と第三ギャップの continuation を得た場合にだけ根が閉じる。今回の `H3ReoptRootAudit.lean` は、10欄と狭幅3欄と continuation の実際の型をLeanから取得した（添付ログ、厳格・独立ともに合格）。第4版の数学側の型は引き続き TYPES-v3、現行再生で用いた parametric 版の文字通りの型は EXACT-TYPES.log。二者の `Need` や `PaperRows` の引数を混ぜない。

先に **第三ギャップの根のアダプタ・既知領域の除外、CENTERED同一Plan容量、共通の入力供給** を進める。G29の固定寸法の検証数を増やしても他の欄や一般G29は閉じない。G29のために全欄を止めない。固定PLUの既走バッチは完了・停止点まで継続し、全行列への新規大量投入は構造・計算費用を比較するまで行わない。

記号：**K**=厳格Lean＋独立カーネルの確認済み宣言。**L**=既存数学・証人が供給元と照合でき、接続やLeaf実装が残る。**U**=実データ・数学・全域性の未照合／未確認。**X**=具体的な誤経路・最終依存から除外。Kの定理が条件付きなら条件は別義務。Uは原論文の反例や真の数学的欠落を意味しない。PINNED-SOURCES.tsvの未発見はこの単一checkout内の検索結果。別pinは下記の通り。

## 全13欄の最小出口と残存義務（PaperInputs宣言順）

| 宣言 | 消費する既存定理・範囲 | 最小残存入力と供給元、限界 |
|---|---|---|
| firstAxes | K `Four.Jet.four_complete`、`firstAxesCell_iff_offTerminal127`、既存短軸。 | L/U: 5≤a≤12、L+5≤c、既知被覆外。a=6のSIX_ONEは `SixOneReceiverToGrid145.grid_of_common_receiver_reduction` の O·R=B·W、hthird、hreceiver、howner、hfactor、hactual を同じη・raw familyのSIX_ONE原列から供給。a=11はElevenの351→294→605、297/549の係数一致、561の実商、六graph、47補正＋3予備行→実ファイバー上界→HIGHER費用→SpanAt。六graphの同時実変分と最終費用はU。固定支持の全射はX。他のa=5,7–8,9–10,12は原 Axes/PROOF の個別長軸端点を適用し、a=12 TWELVE の有限部を使う。 |
| largeFirst | `pencil_grid39`, `balanced_grid40`, `strip_grid34`, `horizon_grid36` と `LargeDispatchArithmetic`。 | L/U: a=48–64、65–99、100–141、142–999、≥1000 の dispatcher を各端点に合わせる。FORTYEIGHT/Fourier・HALL_WINDOW・LINEAR_MIXED・FIRST_1000 の actual-profile が、同一配置の radial 商、実 contact lift、全spark、annihilator と範囲 guard を供給することを照合。 `stationary_fourier_code_open131` は開条件、132は ¬GridSpan 入力であり単独出口にしない。誤った旧E/b不等式はX。 |
| smallWide | `SmallWide.CheckedCatalog148.explicitPureGrid148`、`grid_of_fastShift148`、624と実残差の検証済み部分。 | L/U: 65≤b<600と b≥600 を分け、後者は c+6≤2L と 2L≤c+5。上側の `coreFan_grid_of_actual_charge206` は Strict,13≤a≤24,600≤b,2L≤c+5,3b<E および `¬ ComplexSpan a b c (expected a b c) → CoreFanChargedObstruction206 a b c` が必要。614同一点の hReal/hVert→596→206は未完。558/629→597/595の共通商と615/620/624/626、561の実費用から供給。別高さ・低接触等を正準hで覆わない。下側は元の実rosterと `Split186.grid_of_receiver_polynomial_certificates` の同一パラメータ、同階数射影は等号を確認した区間だけ。 |
| early | K 既存短軸・3一般帯・固定 (14,65,77)、`EarlyScope127`・`EarlyDiagonal127`、第三ギャップは別枠。 | L/U: 奇数両軸の対角と第1/2/4ギャップの差集合。Gap2 (11,17,28;97) は有限61次行列と局所化の型接続を保持し、実物理列の hfront/hcharge_mem/hdrift_eq/hright を原 second-gap の同じ点・商から供給する。有限体代表元をℂの係数と無条件に同一視しない。既存短軸の一般証明は族の仮定を確認して消費する。 |
| smallDeficit | `SmallDeficit87.exact_split : SmallDeficitField ↔ LongSecond ∧ LongThird` は既報strictと独立を混同しない。K `LowDeficit127.row3_of_actual_endpoints`/`row3_of_actual_witnesses`、`critical_at_liveHi`。 | L/U: a≥13、L+5≤c の枝で既存 E≤L+6 の証人適用を確認後、L+6<E≤2b と 2b<E≤3b の実証人。ROW3.md の half-anchor、WIDTHFREE_SECOND、HIGHER (b≥65) と b≤64 THIRD の実列/dual、同じチャートのliveHiまたは下向きに届く証人で供給。L+2〜L+6は既存証人の未照合と原証明未存在を分ける。順位・向きが逆の projection はX。 |
| smallLower | K `Packet.Lower26.smallLower` → `actual_narrow_middle_endpoint`。 | 追加幾何不要。既存 import を保存して使う。 |
| smallUpper34 | K `SplitBatch27.Narrow.smallUpper34` →同上。 | b≤34を保つ。 |
| smallUpper35 | K `SplitBatch27.Upper35.smallUpper35` →同上。 | 35≤b≤64を保つ。 |
| outer | `OuterNearReceiverFrame59.corrected_onto_of_no_relation`、`lift_normalized_minor` と (5≤t≤8) 丸めはK。 | L/U: LINEAR_MIXED b≤3(c−L) と残りのSEVEN/EIGHT。元の四所有者配置で receiver、A₀、(D−uA₁)P、左関係なしを一つの実評価から供給。外側別枝の q'≥150 を全域へ課す・丸めだけで閉じるのはX。 |
| braid | 条件付き `lift_normalized_minor`、既存105＋23行と以後の代表の同一配置局所証明、受信先0の968行拡張と型接続。 | L/U: embedded/full-core、parking/nonparking の実列 C と行 L、正規化 N、hrows/hzero。BRAID_WINDOW の元 rosterで near/core/far/parity/parking を同じ配置へ戻す。CUBEROOT/G52B 条件を構成別に検査。代表形式でも全25受信先と通常補完の被覆が別入力。算術分類や独立な存在証人の足し合わせでは閉じない。 |
| projective | K 108→142の型・同一商の実フレーム、143の条件付き終端。 | L/U: 108の全行 QuotasP/CapacityP と k,d,q,総和から hY/hDense、極大階数点と同一 `b.good`・hRank・hLong・hDef・hOutside を142へ。hOutsideは `strict_screen_room132`、外側実変分と record jet は同じアンカー。未供給は全箱 selector、P側内側の実曲線、小接触直和、同一実記録での費用からSpanAt。 |
| centered | K `paired_all_mass_final` は28,335形式すべての**配送**、`fixedTokenPick_pair_weight`/ `donorBandsOfFixedTokenPaint`、代表の paired/Hall GridSpan。 | L/U: 同じ決定マスクの二帯から `Plan.grid_of_literal_plan_bands` の hc/hp/hs、u/v、cap、mass を供給。 `D.next=succ`、逆巡回1/2の供給元を保持。capacity gateは変更せず、既存数値判定を圧縮ランで全域に供給。別枝Hallは固定ずらし2／arbitrary-marginを実slotへ、positiveは共有WIDE/G28 と残りの層。G29の固定点は一枝の下位目標であってcentered全域でない。massだけでcapacityを含意するのはX。 |
| upper47 | 4つの適用端点、566の `physical_pointwise_rank_upper566` と143は既存線形終端。 | L/U: HIGHER/MARKEDを同じ実商・同じ基点の費用 min(ΔD,ΔP) で接続。S diag(λ) S⁻¹ の局所微分全射は数学的に既知だが、raw core/reserve/markedの物理 readback を供給。INTEGER_CONTACTは本来のbalanced graph/Hessian、CONCENTRATIONは実packed rankの別経路。4条件を他枝へ誤って流用しない。右端1,612,600候補は proof ではない。 |

source pin の補足：`CoreFanGridTerminal206` と566は研究commit 32066b278cf308f941c30ba94b67afad085b5cc6 の `2026-12-19/Lean-Item4-Checkpoint/src`、Elevenは 44444ad2… の `2026-12-18/ElevenCore`。同名版を混ぜない。G29の `WideSharedBlockAssembly.lean` は外部キットの固定SHA 5d102c05bc408eec09641c06a7bb71712bdf4e8ba1b01b5d015b85e5f02e7ba5。未同定の版や未供給の局所入力はその旨を明記し、ここで全内部の型や仮定の供給が確定済みとはしない。

### 第三ギャップは独立した continuation

元 `Need.third` の c=a+b+1 (=L+3) にだけ掛かる `ThirdTail107 a b` と、parametric の `tail` を区別する。該当全組に新rank証明を要求しない。K `ThirdUnified109.known_unified_grid109`、`ThirdWingGate110.third_wing_unified_grid110`、`third_gap_after_thin_matching109` を使う。順序は WingAOPHit110 の真の場合を `wing_aop_grid110` へ、偽の場合は既存matching込みの統合器へ。前者と後者を合成するだけならL（この合成のfresh kernelは未実施）。後者の残る真の入力型：
```lean
thin : ∀ s, ThirdThinBeyondMatching109 a b s →
  GridSpan a b (a+b+1) (expected a b (a+b+1))
neg : ∀ s, ThirdNegativeLeft109 a b s → ¬ WingAOPHit110 a b →
  GridSpan a b (a+b+1) (expected a b (a+b+1))
```
薄枝は `ThirdThinLeft109 a b s ∧ thirdSurplus109 a b < leftoverOwners109 a b*(a+b-2)`。既存の k≥6 薄族は再利用するが一般任意の残差はU。負枝は元の有限境界 `(a<25 ∧ 2*b≤(3*a−1)*(2*a−1)) ∨ (25≤a ∧ a<116 ∧ b<696)` に全guard・証明済み領域の差集合が必要。旧512はWing前の実験集計であり現在の厳密残数ではない。残る幾何は原第三ギャップ論文を照合し、未照合を原証明の欠落と言わない。既にある同階数射影と幅ごとの算術区間被覆は、元の定理の仮定を保って再利用する。

## CENTEREDの成功を横展開する位置

- **BRAID**：donorの符号付き荷重・parkingの実slotを run にし、同じcore構造型の区間端だけを検査。局所階数と同一点は元の3構成へ。算術圧縮で `hrows/hzero` を代用しない。
- **UPPER47**：同階数端・整数費用の区分を共通化。INTEGER_CONTACT の上限判定をfloor列挙でなく署名付き不等式に、HIGHER/MARKEDの同じ物理レコード上の費用比較を共通化。実Hessianは別。
- **LOWDEFICIT/early**：同階数の右端証人は下向き、必要な有限ガードは区間・剰余セルに移す。Gap2や第三ギャップのoriginal chart受け渡しは別に確かめる。
- **largeFirst/outer**：有限な遷移・slot数の台帳には run／単調性を使えるが、無限幅の実receiver／generic jet は一般定理の実入力を供給する。

## 公式提出の境界（再取得した一次ソース）

2026-12-20、公開checker main pin `48b5365d4c77403276aceba7271eed4d2f8c7109`。 [lint.py](https://github.com/lefttosolve2/open-math-agents/blob/48b5365d4c77403276aceba7271eed4d2f8c7109/tools/lint.py#L857-L909) の既定512KiB、対象ファイルの先頭は指定import（子では親reduction）、以降はMathlibのみ。 [large_proofs.txt](https://github.com/lefttosolve2/open-math-agents/blob/48b5365d4c77403276aceba7271eed4d2f8c7109/tools/large_proofs.txt) に 0805/3777/Friedland の該当例外は確認なし。 [check.sh](https://github.com/lefttosolve2/open-math-agents/blob/48b5365d4c77403276aceba7271eed4d2f8c7109/tools/check.sh) 依存1200秒・proof1800秒、公理はpropext, Classical.choice, Quot.sound。native_decideや外部実行結果への依存を採らない。研究環境の最大約3.1GiB/tileは公式の合格を保証しない。提出用は外部証明書ファイルの参照・研究モジュール群のimportを前提とせず、既受理の親reduction＋必要なMathlibのみから監査する。分析目的の `#check/#print` はこの研究アーティファクト専用。公式lint/compileを通す証明はまだない。
