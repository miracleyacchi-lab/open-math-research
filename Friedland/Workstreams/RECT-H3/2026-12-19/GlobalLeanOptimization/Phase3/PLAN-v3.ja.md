# 長方形 H3 最適化 第3版：確定した設計と残る数学
2026-12-19。第1・第2版への差分。新規 Lean 実装、ビルド、担当変更、公式 reduction/PR は行っていない。設計承認後に着手できる範囲と、証明をまだ供給できない契約を分ける。

## 1. 第一候補を固定する
**D = B を先に、A を測定し、C は必要時だけ。** 研究側は `Backwards107.literal_h3_iff_paperRows`＋狭幅3端点＋既知領域の和＋元スコープ上の同臨界階数右端。提出側は受理済み R1/H1 と明示的な4族の除外を再利用し、残る公式 `H3.R1.H2` を第一候補にする（別の長方形 H2 ではない）。`literal_child_iff_paperRows` へつなぐ。full の根も `ReferenceExclusionsSlim136` で照合する。

| 提出経路 | 採否 |
|---|---|
| A：単一 proof に必要宣言だけ | child の実出口でサイズ/RSSを測って採用可。不採用理由は計測結果で示す。研究 archive の容量は提出サイズの根拠にしない。 |
| B：公式 R1 と H1 を使う | 第一選択。親の proof や accepted sibling を研究用の同名抽出ファイルで代用しない。 |
| C：追加の公式 split | 一本が検証制約を満たせないときだけ。真の独立した2～4前提として提出できる型を作る。単なる別名・同義変換ではない。今回は作成も提出もしない。 |
| D：組合せ | 採用。B→Aの候補を先に縮め、Cの要否は測定後に決める。 |

[固定 lint](https://github.com/lefttosolve2/open-math-agents/blob/9d7899da09e5482a3db161e9052164d51df76739/tools/lint.py#L857-L909) と[公式チェッカー](https://github.com/lefttosolve2/open-math-agents/blob/9d7899da09e5482a3db161e9052164d51df76739/tools/check.sh#L148) の前提：512KiB（対象 ID に例外なし）、最初は正確な親 reduction import、追加は Mathlib のみ、許容公理 propext / Classical.choice / Quot.sound、依存1200秒・proof1800秒。研究環境は依存キャッシュと各モジュールの strict/独立カーネルを別々に測定。将来、offline harness で exact solution の `ConstantInfo.type` と値の依存集合をたどり、許可親/Mathlibまでで止める。必要な定義、定理、インスタンスのソースを選択して UTF-8サイズ・公式 lint・clean build を実測。自動抽出したファイルの正しさは再コンパイルまで未確定。コンパイル済み成果のアップロードを前提にしない。

## 2. 縮約の最小経路：新規一般定理は不要
**採用する葉のインターフェイスは既存宣言そのもの**。実標点 x,y,z と `F=(tangentMatrix x y z).mulVecLin` を使う。古い実接行列の記法との転置は `tangentMatrix_action` で照合する。

1. **元の有限体接行列の全射が直接検証できるなら** `grid_of_mod_tangent_of_modulus_le`（`SmallModGrid`）または `grid_of_complex (complexSpan_of_mod_tangent x y z h)`（`ProjectedTangent`）のみ。p≤2abc+1 のとき標準代表元が公式格子に含まれるので補間さえ不要。大きい p では元の接行列から補間する。
2. **疎なピボット解がある場合**：第3腕をスライス別に D=(A;B)、Aを r×r、Bを E×r。Fp上で A の全射（消去による右逆でも可）を検証。実 x/y 速度の選択列を T とし、各スライスで A Xₖ=T_{P,k} を検証。Sₖ=T_{Q,k}−B Xₖ。**速度列の番号を共有して**全スライスを縦に積んだ S の全射だけを証明する。単独各 Sₖ の全射を同時全射と見なさない。
3. **上記の数学的証明**：任意の目標 (p,q) に対し A d=p の第3腕を選ぶ。残り (0,q−B d) に対し S v=q−B d を解く。実速度 T v に第3腕 −Xₖ v を加えると厳密に (0,S v) となる。したがって元の F が全射。数学上は adjugate・階数等式・複素側の S・逆方向すべて不要。Lean は `ProjectedLift.lower_block_surjective` に対応させ、v→実腕への挿入とスライス別補正の等式を `Matrix.mulVec_mulVec`, `map_add`, `map_sub` で検査。最後は元の Fp の全射を既存終端へ。
4. **自然に疎な消去写像 W がある場合**に限り、別経路。D の左逆 U を持ち、U D=1、W D=0、(U,W) が単射とする。W s=0 なら s と D(U s) の (U,W) 像が同じなので s=D(U s)。逆も自明。従って核=実第3腕の像。ここでは余次元の finrank を求め直す必要なし。`ProjectedTangent.grid_of_mod_projected_tangent` の実引数を π=W のスライス版、e=D、u=第3腕挿入、Dcertificate=id として `hp, he, hu, hD` を供給。`SmallModGrid.grid_of_mod_projected_tangent_of_modulus_le` が使えれば優先。**ピボット解と W の証明を重ねて要求しない**。
5. **必要十分性は数学仕様として維持し、提出 DAG から除外**。第2版の固定ピボット・2ゲージ座標の非消滅開と `fan_generic_poly_rank294` の元行列の全階数開を同じ `MvPolynomial` 環で交差すれば逆向き。`surjective_iff_projected_and_kernel` は既存だが、全射の十分方向には使う必要なし。一般化した縮約ライブラリ、新しい adjugate 計算器、全受信先の複素 S を定義し直さない。

**最小の新規 Lean 作業（今は未実装）**：各証明書が出す具体的な列挿入・補正だけをその family のファイルで示す。次の型は既存 `ProjectedLift.surjective_of_projected_and_kernel` をそのまま利用する場合の、追加ライブラリを要しない出口である。
```lean
-- 実際には既存宣言を apply する。再実装しない。
(F : M →ₗ[K] N) (π : N →ₗ[K] Q)
(hp : Function.Surjective (π.comp F))
(hk : ∀ n ∈ LinearMap.ker π, ∃ m, F m = n) :
Function.Surjective F
```
K は `Semiring`、M/N/Q は `AddCommGroup` と `Module K`。疎な有限項の証明は `LinearMap.mem_ker`, `LinearMap.mem_range` と線形性だけ。大域の存在に必要な場合のみ多項式非零積。異なる点や素数の局所データは「それぞれのガードの非零性」を証明できるが、読み戻しは全受信先で同じ標点。

## 3. CENTERED：実配置を返す最短の既存入口
従来の `Plan.grid_of_acceptance` よりさらに薄い `RectangularH3.Centered.FloorRoster.Plan.grid_of_numerical_masks` を採用（`CenteredCyclicNumeric` の固定 source と replay 記録）。新規の Round/Bank/PairBook/ソート/実配置/受信先積は不要。型を `TYPES-v3` にソースから収録。証明担当は既存 `Plan` のデータ（next,primary,secondary,tail,diff,mask）と `tailFits,debt,protectedCore,protectedTail,width,sizeFits` を与え、cyclic の `hc,hp,hs`, cap, demand を上の定理に渡す。`CenteredSeparated.grid_of_separated_numerical` は離れた receiver に限り cap を不要にする。

paired 28,335形式の**構成アルゴリズム**は既存 `centered.py` の記述と照合：
- Mᵢ=⌊(i+1)r/a⌋−⌊ir/a⌋、next=succ、dᵢ=Mᵢ−(b−M_{i+1})。各 donor の2宛先と floor roster を固定。必要量は `CenteredHistogram.automatic_delivery` の中点式で選ぶ。元の整数到達と符号、Nat の切捨てを確認。
- 尾部長を紙面規則で決め、受信先が詰まるとき forced token を先に確保。残りを `CenteredPaperChoice.paperMask` の整数ビット到達集合で選び、逆辞書順に展開。`CenteredMaskSelector.selectorMask_test` と `paper_selected_mass` で bit と選択和を結ぶ。
- **新たに証明できる計数同一性**。core 長 k=M−q、core token ℓ<d は自身で d−ℓ 回、後続 core の k−1−ℓ 個で各1回現れ、総重み k+d−1−2ℓ。tail token k+ℓ は自身で d−ℓ 回、後続 tail の q−1−ℓ 個で各1回、総重み d+q−1−2ℓ。その他の bit は現れない。各 slot の `rawWeight−1` を二重和で数えると、secondary 側は選んだ token の重み和、primary＋secondary は M·d。計数式は `CenteredMaskWeight.rawColor/rawWeight` の定義と照合し、`Finset.sum_comm` と二範囲分解で一度だけ形式化する。単に重み総和を合意するだけでは実 slot cap は示せない。
- 全ての g で `paddedCount` の閾値式を既存の対向ソート同値に渡す。`CenteredPaperFree147` の2構成は、読み取り計数979,951/983,129 owner-site の**到達性**を既存の条件で扱う（全 owner で両者の和条件を満たす27,496形式）。3,178 site の残りの離散到達は exact decoder 検証。**cap は到達性と別**。separated または自明 cap により全 receiver を処理できるのは再計数5,724形式。残りをこの2つだけで消してはいけない。
- 未完：28,335全域で、決定的 `Plan`、forced/free の整合、各 g の実マスク容量を出す完全性の証明。既存 Cnum の全件再生は反例探索と設計根拠。個別 rank 証人を出し直す必要は無くなったが「全域の構成確定」ではない。特に `chosen mask` の cap を reachable で置き換えない。

後から追加する最小ファイルは `CenteredPaperMaskMass.lean`（`CenteredPaperChoice`, `CenteredMaskWeight`）と `CenteredNumericDispatch.lean`（`CenteredCyclicNumeric` と算術証明）。後者の外部出口は `∀ {a b c : ℕ}, Backwards107.Late Backwards107.child a b c → 25 ≤ a → a ≤ 47 → b < 4*a → c+6 ≤ 2*L a b → GridSpan a b c (expected a b c)`。これは paired のみなら不足するため、残る h=2/3、positive の既存経路も統合して初めて完成。paired の受理点は証拠表で条件付き endpoint として保持する。

## 4. BRAID：三型で共有できる実証明と残り
採用した算術 classifier の三型（parking/full-core、nonparking/full-core、nonparking/embedded）の完全性は、第2版の固定算術ログと一致する。これを Lean の全域 classifier に結び付けるまでは independent-core を一般に不可能とはしない。実数学の共通部分は `BRAID-COMMON` §1–3 を次の一系列にまとめる。

1. g の実所有列 Y_g と先行所有列 Y_(g−1) を、各商への射影を同時に全射にできる開条件で選ぶ。`min M ≥ max K` と一般の列空間で、二商への直和写像が全射。したがって donor 行を successor の像の中で動かしても successor 商を固定したまま g 側の射影を自由に選べる。ここで稼ぐ自由変数は**元の donor の列**であり受信毎にコピーしない。
2. 同じ g で i=g−2、次に j=g−3 の順に固定する。各 slot で独立な係数ベクトルを、既に埋まった像を割った商の独立列に送れる。容量は `総 slot 負荷≤K_g`。すべての slot の非零条件は同じ有限変数環で交差。第3軸は g の quotient に関してだけ実 Z 列を slot 軸に特殊化し、他受信先をその特殊点で同時に固定しようとしない。
3. **相違は残余 core の下限と駐車の証明だけ**：parking/full は駐車先の空きと parking 後も d_j 本以上の core が残る条件を使用。nonparking/full は追加の空き slot を明示し、full normalized CUBEROOT の実小行列式。nonparking/embedded は同じ CUBEROOT を `min(K_g,p_i−3)` に埋め込み、失う階数が slack 以下とする。固定符号、parity 枠、残った普通列の実 rank-one 積による補完は三型で同一。予約した枠の未使用面積は得た階数と数えない。
4. **代数的読戻しの十分条件**：元の矩形 J の実列結合として M=J C を取り、正規化が `L*M = diag(X^order)*N`、det N(0)≠0 であることを示す。既存 `RectangularH3.PaperOuter44.Receiver.lift_normalized_minor` の帰結で、全非零条件を満たす同じ標点で M の非零 det を得る。C の分母は先に払う。長さが変わる複数スケールは一段ずつ同じ手順。全 g の局所 open を `Split186` に渡せるのは receiver の物理型が一致するときだけ。`GridSpan` には元の公式行列の全射を介して戻る。

根拠が紙面で書かれていることと、classifier が返すすべての tag で上記の **実列結合 C、同じ商の P_g、非零の具体的な小行列式が構成できた**ことを区別する。今回の監査で確定した共通証明は1–2と「4の等式があれば読戻せる」部分。各スケールの exact row combination、三型の全数値 guard から所要条件への照合は未閉鎖。`BraidTypedCuts.lean` は整数 selector、`BraidActualReceivers.lean` は1–4の証明だけを所有。終端の正確な型は `TYPES-v3` の `PaperRows.braid`。既存頂点を機械的に別枝へ適用しない。

## 5. UPPER47：共用できる枝と共用しない枝
- **HIGHER と MARKED は一つの線形代数終端**：`physical_pointwise_rank_upper566` が `R,motion,flag,dZ` と pointwise hReal/hVertical だけから `finrank(range R)+finrank(range dZ)≤finrank X`。定義された幾何チャートから同じ基点の引数を渡す。`HigherSameRealizedCharge143.higher_pointwise_comparison_of_actual_charge143`（strict 13.146秒 / 2,521,460 KiB、独立 replay 4.219秒 / 2,167,608 KiB の既存ログ）が支払いと境界を足した終端を持つので、同じ rank sandwich を新設しない。
- **共通化の数学**：各実セル λ に所有者の部分空間の和 C_λ を一度だけ置く。dual test は ∏ C_λ⁎。実 record が各セルの自由なベクトルを独立に動かせるとき、その test への評価は全射（部分空間の汎関数を補空間上で零として延長）。実変分から Rv+motion x=0、垂直変分から motion x=0 かつ flag x=dZ u が得られるなら、range R≤range motion、range dZ≤flag(ker motion)。rank-nullity で566の不等式。primal の制約空間には各 Bᵢ の和に対する線形写像を用い、同じ延長を使う。実 record differential の全射がない場合は test への全射を仮定なしに得られない。MARKED の共有セルの損失は両側を別に評価して `min(ΔD,ΔP)`、二重引きしない。
- **INTEGER_CONTACT は別経路**：記録支配性を要求しない。実接触旗から均衡グラフの射影不等式および圧縮 Hessian の証人。整数 classifier は平方根・二分探索・最適選択を形式化しなくてよい。閾値の整数解 h の二次式≤0、直前またはすべての h′<h で >0、選ばれたブロックの和の下限だけを検査。Hessian は最適 e でなく直接 rent と面積・空き不等式を通る e を採用。差を Nat の飽和減算で暗黙に置き換えず、符号を確認して ℤ で払う。従って 566/143 の入力のために hDense を追加する必要がない。
- **CONCENTRATION は別の構成証明**：実 packed owner の rank 下界から §2 の直接全射へ。欠損旗の存在を要件にしない。positive と divisible-half は古い実幾何を使い、a∣r の既存端点で half-a を済ませない。有限 MARKED branch の modular 証明書は縮約から戻せる場合のみ解析を省略。
- 旧 `CoreFanGridTerminal206` は a≤24,b≥600 と adaptive k の専用型。UPPER47 へ直接 import して流用しない。共用は566/143の線形部分だけ。UPPER47 の `c−w>1`、`r>c` などは元の数値ガードから各 consumer が実際に導く。実集中・交差費用、MARKED の実 jet はこの監査で全域に証明していない。

## 6. 無限領域の優先順位と新しい短縮
### ElevenCore：縦リフトを要求する案を除外する
`literal_max_implies_gale_max351` から canonical Γ の最大階数を移し、`support_rows_in_gale_range294` で既存の **ordinary restricted lift** を使用。`actual_contact_fibre_rank297` と `actual_support_rank297`、`support_motion_covector549` は同じ raw label と pair frame が一致する場合に再利用する。full support の `full_literal_word_support551` は別枝で、非 full に使わない。B1 の「別の一般的な最大階数」を新設しない。`support_motion_readout133` が必要とする hSupport と実点の一致は保持。B2 の全ラベルを `P∩K_i` に固定した全射は次の反例で棄却。

反例：W=ℂ³、P=xy 平面、Γ の2行を (1,0,1,1),(0,1,1,2)。K₁=span((2,4,0),e₃)、K₂=span((3,7,0),e₃)、K₃=span((1,1,0),(1,0,1))、K₄=span((1,3,0),(0,1,1))。F=(−(2,4,0),−(3,7,0),(1,1,0),(1,3,0)) は非零核で P を張る。全体の作用は K₁,K₂ を消した後、K₃,K₄ の2つの P 外方向の係数が平面の残り2条件について行列 [[−2,1],[−7,6]]（det=−5）を持つので全射。一方、縦側の (P∩Kᵢ) の直和は次元4、目標 P² も4。F が非零核にあるので全射でない。したがって、最大階数と w>0 があっても縦の onto は従わない。
 
同じ Γ に対する正しい分解：A を実の ordinary lift 写像で全射、D を支持変分とすると、`P^h / A(ker D) ≃ range D / D(ker A)`。双方を元の速度空間に引き戻した核は `ker A + ker D`。この障害が消えると別に証明できるときのみ固定支持 lift が全射。一般の実 descent では **動く支持を保持した上でチャート内で読む**。Eleven の具体的な canonical Γ, actual fixed-pair arc, single realized record への整合は残る。別チャットの draft がこの反例を解消する証明として扱わない。

### PROJECTIVE：hDense の再実装を削除
`ProjectiveDominantAfterRadials108.projective_record_after_radials_of_P` または `_of_cuts` の結論 `ProjectiveDescended` を分解すると、`ProjectiveDescendedContact142.actual_projective_descended_contact_dense142` の hDense が既に存在する。`K=ℂ, H=Anchor k, L=Tail a k, C=Fin b, R=Σ j, Outside a q j, W=Fin E`、`sel=ownerSel eb` を同一の es,eb,Y で取る。`card R=ab−E−k`、`card Rim=ab` から `Fintype.equivOfCardEq` で e を供給する。142の `hRank,b,hb,hLong,hDef,hOutside` は勝手に落とさず、実最大階数の欠損仮定から同じ点の入力へ接続する。**欠損 locus の稠密性を再証明する必要はない**。142の枠は各非零テストで存在し、全テストに1つの同じ枠を要求しない。残るのは数値箱ごとの QuotasP/CapacityP、actual rank と支持、同じ費用の143への接続。

### CORE_FANS：hReal/hVert を同じ基点で組む
- hReal は既存614の joint raw-open/onto seed、615の真の基底、594/621の補空間と再基底。599＋`CoreFanAffineRawLabelled619`＋622 で真の切断を輸送し、618→620 が `π*dH=(π*dF)*B`、624 が実 record の微分相殺。私有列方向は既成のゲージ。内側次元一定、内側基底の可逆性やその微分を追加で証明する必要はない。一体版619/625はメモリエラーの記録なので検証済みとして選ばない。
- hVert は558の同じ `seed,Q,dZ` と基点を629へ。627で固定実ペア、626/577で固定セルと私有ゲージの差が0、620の列ジェット。558の残差式から実 dZ が物理商の像に入ることを選んだ外側基底の値で示し、射影の像への制限を取る。その上で595の外側座標が π*dF と一致する。597は既存の因子 d′ が入力なので、因子化の存在を597だけで済ませない。正準の高さと b≥600 の仮定、低接触・別高さの閉鎖はまだ必要。

### largeFirst / smallDeficit / early / outer
第2版の先行出口（各 axis divisibility、低分母、pencil、flag-band、balanced/paid）を `KnownRoutes` で一度だけ適用。`early` の第3ギャップは `ThirdThinRemainder109` と軸固定の3端点、smallDeficit は E≤L+1 の K と E≤L+6 の L を分け、`SmallDeficit87.exact_split` の LongSecond/LongThird の真の証明だけを残す。outer の実スロットの rank/quotient/clear は `OuterNearReceiverGraph52`～`OuterNearReceiverFrame59` の一連を使い、一般 Laurent frame を再証明しない。largeFirst の actual-profile は現時点で未知部分の全域を覆うと確認できない。これらの無限残域を個別計算に置換したとはしない。`TYPES-v3` で元の適用域と未達出口を固定する。

## 7. 独立した作業単位・完了条件（承認後の配置案）
既存10の外部欄型は `TYPES-v3` に verbatim、総合型は既存 `PaperRows child`。下の割り方は「欄の数だけ Lean を作る」方式ではない。有限・解析で証拠身分の異なるものは同じ担当でも別モジュール。すべての支配性を先に証明できたと報告しない。

| 単位 | ファイル候補・必要 import | 出口と完了判定 |
|---|---|---|
| G：既知域・同階数端点 | `KnownRoutes.lean`, `PaperOrder126`, `PlateauEndpoint`, 各 A の薄い terminal | `∀ {a b c : ℕ}, Strict a b c → V₃ a b c → GridSpan a b c (expected a b c)`。V₃ は実際に登録した gets-GridSpan 型の和のみ。元スコープで Cap → 既知の射影閉包を引く → 残余 dispatch。K* の昇格は同一 source/import manifest の検証後。 |
| F：実接線証明書 | branch certificate、`ProjectedTangent`、必要時 `SmallModGrid` | 指定した `x y z` で `hp,he,hu,hD` または `Function.Surjective (tangentMatrix x y z).mulVec`。Fp の全射の読戻しを完成した時点のみ既知域へ追加。公式格子は p に応じ既存終端。共通ライブラリ再実装不要。 |
| C：CENTERED の有限受理 | `CenteredPaperMaskMass`, `CenteredNumericDispatch`、`CenteredPaperChoice`, `CenteredMaskWeight`, `CenteredCyclicNumeric`, `CenteredSeparated` | `PaperRows.centered`。paired の入力を `grid_of_numerical_masks` に渡す。既検証の catalog 886 を引くと、paired の候補は27,449形式以下（他の一般ゲートを引く前）。マスク到達と隣接容量の双方を証明。h=2/3・正予算は同じ外部出口にのみ統合。 |
| B：BRAID と代数特殊化 | `BraidTypedCuts`, `BraidActualReceivers`, `OuterNearReceiverMinor54`, `SplitGeneralReceiverOpen186`（型一致時） | `PaperRows.braid`。整数3分岐・旧 HALL/mixed の到達域と実 proof を分離し、各受信先の `readback` が同じ Y,Z 上で成立することをチェック。full/embedded の物理的 rank を確認するまで単なる受理帳票。 |
| R：実記録と費用 | `HigherSameRealizedCharge143`, `CoreFanPointwisePhysicalUpper566`, 108→142, actual support modules | `PaperRows.projective` と `upper47` の HIGHER/MARKED、CORE_FANSの `CoreFanChargedObstruction206`。判定は実基点1つ、二種の actual jet、費用を同じ座標で満たすこと。別型の INTEGER_CONTACT、CONCENTRATION、Eleven の普通 lift は専用に保ち、強い「縦 onto」は禁止。 |
| S：その他の無限構成 | `SmallDeficit87`, 第三ギャップ, firstAxes, outer, largeFirst の既存出口 | `PaperRows.early/firstAxes/smallDeficit/largeFirst/smallWide/outer` の上にある数学の残り。単一のダミー predicate へ移すのでなく、実軸・欠損・finite caps の具体的な未処理を別請求。Eleven と CORE_FANS は R と接合し、同じ rank 比較を二重実装しない。 |
| O：公式包装 | `PaperOrder126`,狭幅既存3欄、公式 parent | `literal_child_iff_paperRows` の child、full へ `reference_h3_iff_child_slim136`。将来の検証で exact 依存、byte数、elapsed、RSS、許容公理を記録。提出は別指示までなし。 |

Lean での検証順：数値エンジンと geometry を別 import → 指定 field の型で小さい代表1件を strict/K → 全域の数値完全性と原型 provenance → 既存物理終端で本番 → 最小の leaf を提出条件で計測。K にするまでは A/B/Cnum/D/E を維持。Mathlib は `LinearMap.ker_eq_bot`, `LinearMap.finrank_range_add_finrank_ker`, `Submodule.eq_of_le_of_finrank_le`, `LinearMap.dualMap_surjective_of_injective`, `Fintype.equivOfCardEq`, `Finset.sum_comm`, `Matrix.mulVec_mulVec`, `MvPolynomial.funext` など、実際に pinned ソースと型が合うものだけ使う。定理名照合はビルドで型を通した証拠ではない。生成系は `native_decide` や証明の代わりの外部戻り値を使わない。

## 8. 追加の狭幅短縮と完了判定
pairedのマスク到達3,178 site は三種（even balance 2,344、forced full-tail 310、forced odd balance 524）。偶数列は2で割って連続整数列になり、部分和の区間を接続。forced full-tail は既存連続区間を `has147_append_interval` で拡張。forced odd は先頭2bitを除くと既存 `pairOdds147 (d−1)` そのもの。1,294 の局所 tight site の (Kprimary−d,Ksecondary−d)=(1,0) は算術再生で確認。2先頭bitを primary にすると各評価は少なくとも1主 token を持つため、secondary≤d と primary≤d+1。これは個々の上限であり相手と重ねた容量を証明しない。

ヒストグラムの実検査も削れる。両荷重が 0..K の範囲なら t=0,K+1 と A の正の荷重だけ検査すればよい。抜けた整数 t に対し、t以上の最小の A の値 t′（なければK+1）を選ぶと #A≥t は変わらず、#B≥K+1−t は t′ まで弱増加する。従って元の全閾値条件が従う。印刷された数値ログを信じるのではなく、この補題と実読み戻しに分ける。新しい理論の cost は小さく、CAP の隣接受信先証明は依然必要。

**設計凍結を推奨する部分**：公式への経路 D、共通 Reduced 証明器の「既存のまま使う」方針、CENTERED の最短 typed consumer、108→142、294/351/297/549、566/143、算術と実幾何の分離。ここを再設計し続ける効果は低い。
 
**第3段階の完了条件にまだ達しない理由**：CENTERED paired の全隣接 cap と形式全域 typed dispatcher、BRAID 三型でのすべての実行列の読戻し、UPPER47/PROJECTIVE/Eleven/CORE_FANS/largeFirst の実幾何の残り、全 source/log の pin 完全一致が未証明・未照合。定理型の境界だけ固定できる箇所と数学の内容まで確定した箇所は別。未取得ファイルが来れば旧計画を捨てず、(i)実ソースの blob/pin と既存型を照合し、(ii)局所／終端を分類、(iii)A に昇格した出口だけ V₃ に追加、(iv)Cap はそのまま集合差を取り直す。資料取得待ちだけを理由に全設計を止めないが、欠けた数学がある間は「完成」と報告しない。
