# 長方形 H3 全体：最適化計画 第2版
2026-12-19 JST。第1版を補う差分。**Lean 実装・提出・担当変更は停止のまま。** ここで証明したのは共通の同値判定と圧縮の健全性であり、H3 の新たな全域証人ではない。

## 1. 使う統合器と残存領域の定義（厳密）
第1候補は変更しない：`Backwards107.literal_h3_iff_paperRows`、狭幅3欄、公式スコープで先に固定した `Cap`、同階数射影、3証明系統。研究で `PaperRows full` を使い、提出パッケージでは既存公式 R1/H1 を活用できる `child` と比較。child の除外を公式の範囲変更にしない。

既存の無条件の出口だけからなる述語を `V₂(a,b,c)` とする。第1版の V に証拠索引の A 群を追加し、条件付き CENTERED 全域や局所階数だけの CORE_FANS は入れない。`Covered₂(a,b,c) := ∃ d, c ≤ d ∧ Strict a b d ∧ expected a b d = expected a b c ∧ V₂ a b d`。**この証拠スナップショットでの厳密な集合差**は `Strict a b c ∧ ¬Covered₂ a b c`。同階数射影による閉包は `grid_on_smaller_critical_plateau` と小寸法での再格子化。最大既知点より下を一括で消し、既知点より上まで消さない。`Cap` をこの集合差で再計算しない。

| 残存の区別 | 厳密な入口と判定 |
|---|---|
| 有限 | CENTERED, UPPER47: `25≤a≤47, b<4*a`。BRAID、PROJECTIVE: `25≤a≤47, 4*a≤b<400*a`（旧 projective の outer 交差は先に処理）。smallWide の `b<600`。`Upper` が c を束縛。集合差は有限だが、個別証明書は要求しない。 |
| 無限の候補域 | early/firstAxes/largeFirst/outer、smallWide `b≥600`、smallDeficit の非有界枝。既知の一般端点を先に適用。例えば a 固定で b→∞ だからといって、その全体が未証明だとは推論しない。 |
| 既存証明の移植 | 真の型付き証人、または必要な条件が紙面に証明済みで exact terminal までの物理対応が照合済み。CENTERED paired の型付きプラン・算術受理部分が主例。 |
| 数学の接続が未確定 | UPPER47 の実集中・交差電荷、Eleven の w>0 における実降下、CORE_FANS の高低を同じ配置で閉じる入力、PROJECTIVE の hDense、largeFirst の一部 actual-profile。紙面の記述やテストのみでは有効な GridSpan として扱わない。 |

全過去・別チャットを含む最大の V は未確定。したがって上表は残存集合の形式的構造と、どこまで厳密に差を取れたかの記録であり、「全未解決形式の一覧完成」ではない。

## 2. 窓の数を証明数にしない

### CENTERED：優先度を最も上げる
第1版の「試験1形式の184/186型から一般化」は paired では不要。既存の
`RectangularH3.Centered.FloorRoster.Plan.grid_of_acceptance`
は同一実ロスター `D.round`、各受信先の `Bank`・`PairBook` を受け、ヒストグラムと配達必要数から**直接 GridSpan**を得る。`CenteredPairedCounts151.grid_of_paired_counts`、`CenteredBudget149.grid_of_unguarded_paper_budgets` は共通の下流の既定ルート。後者は固定2ドナーの PairBook ではなく任意 depth、ただし `EmptyFree`、`AllReserved`、slot cap、demand は残る。これらは実接空間に接続する証明であり、帳票の数遊びではない。

- **paired 28,335**：`CenteredFloorRoster/CenteredFloorRound`、`CenteredDefaultPair`、`CenteredMaskChoice`、`CenteredMaskRoster140`、`CenteredRawHistogram`、`CenteredMaskSelector` は実装・ログがある。新規実装は `Plan` と `Bank/PairBook` を決定的に返す一つの受理証明に絞る。旧データを使う場合も、512KiB の提出ファイルへ全形式を埋めない。共通の箱・巡回・mask weight の式を優先。`Plan.grid_of_acceptance` に入らないデータを押し込まない。
- **負の Hall h=2/3 等 4,495**：`CenteredBudget149` に乗せる候補。既存の任意深さの `SlotMap` に対し、余白配分→実ラベル、`EmptyFree/AllReserved` の対応が未照合。paired を h=2/3 と同一視しない。
- **正の canonical 259,730**：E=f(u) 2,798、厳密層で uc≤r 2,081、uc>r かつ a≥3u 174,350、uc>r かつ a<3u 80,501。前2枝は既存の exact equality / sliced matching を型で照合。後2枝は既存 WIDE-even/odd と G28。後者では u≥9 が a≥25, a<3u から従う。したがって CENTERED のためだけに薄い `POSITIVE_T45` の u=4,5 の全域を実装しない。`G28` の (u,a,d,n) と合同・一次不等式を端点に圧縮する紙面経路を使う。全域実証明への再格子化は必須。数は第1版の総数の分割であり、K への昇格ではない。

**ヒストグラム圧縮の証明**：slot 数 e まで零で補った二つの非負荷重を A₁≥…≥Aₑ、B₁≤…≤Bₑ と逆順に置く。すべての i で Aᵢ+Bᵢ≤K と、すべての整数 0≤t≤K+1 で #{A≥t}+#{B≥K+1−t}≤e は同値。前者に反する i では t=Aᵢ（大きすぎるときは K+1 に切る）に対しそれぞれ少なくとも i と e−i+1 本。逆に計数が e を超えるなら先頭と末尾の閾値位置が重なり対応する和が K+1 以上。これで席ごとの階数ではなく、**正規化の上で荷重が入ること**を合計で検査できる。受理済みの実列の補題は 149/151/AcceptedPlan 側で再利用。紙面の midpoint 選択・mask 到達性と同時に成立する証明は依然必要。部分和が到達可能だというだけではヒストグラム条件は出ない。

### BRAID：採用 classifier の三型だけ
`BRAID-COMMON.ja.md`、`braid_window.replay.log` の 993,694 区間は、parking/full-core 655,759、nonparking/full-core 337,161、nonparking/embedded 774。本ルートには separate-core が0件。Lean の dispatcher の全域性を同じ exact classifier に結び付けられれば、**separate-core の幾何は今回の提出依存から除外**。これは未確認形式の枝を勝手に捨てることではない。
- 前段の HALL 入口は 3t≤b または t(t+a+3)≤2(a−7)L；mixed は b≥150a, b/3<t≤12b/25。どの枝も実証人を返す端点が必要。区間上限 D′ を実 D=max dᵢ の代わりに支払い式 W·D に使わない。
- 各形式の定型出力は roster、同一生変数 Y,Z、slot/cap、実 quotient、core 型のタグ。`Split186` への読戻し型が一致する場合だけそのまま使う。BRAID の重複スロットや quotient core を CENTERED の PairBook に型だけ合わせて押し込まない。
- full と embedded の `CUBEROOT` は要求されたサイズでの**必要な下限だけ**を輸送。通常スケールの `RectangularH3.PaperOuter44.Receiver.lift_normalized_minor` を下の代数化に再利用。3タグと HALL/mixed の境界を検査。

### UPPER47：真の一般端点から先に引く
`long_of_either_divides`（L。特に b∣r は `WideFinal29.integral_middle` に K）、`Wide29.denominator_le_four`（L。別Kを照合済みの枝は別記）を候補として数値比較。2ゲートだけと同階数射影で、3,108,036形式・1,699,694右端から **2,964,030形式・1,622,875右端**。a∣r または b∣r で 63,655右端、第三軸の分母≤4で追加13,164右端。これは署名付き Lean 端点の**条件を算術で数えた**値で、全点Kや V₂全体の確定値ではない。さらに matching と偶数第三軸 pencil の2ゲートも合併すると、候補は **2,943,476形式・1,612,600右端**。`Boundary.Matching.grid_of_matching_budget` は t=ceil(E/L) を、`ShortPencil.Wide.grid_budget` は n=ceil(c/2), t=max(3,ceil(2E/L)) を使用。後者の GridSpan a b (2*n) r は固定 r のまま第三軸を射影するので、2n での Strict や expected の一致を仮定しない。計数は同梱スクリプトの exact census。

次に紙面の7タグを使う：positive 347,691、divisible 53,126、tail-only 2,908、concentration 766,540、higher 491,688、contact 37,694、marked 47（先の2ゲートを引く前の排反分類）。117有限体系・5,448 stripped 形式は **実接線に戻せる同型・埋め込み**がある場合のみ輸送。even a の (a/2)∣r は a∣r と同じではない。タグ単位の構造証明＋7述語の分岐だけ作り、170万個の独立 rank 証人を前提としない。集中・contact・higher の実記録を単一のファミリー証明とまとめられるかは同一の仮定を読み戻せるかで判断。実記録の有無を数値タグで置換しない。

## 3. 数学的に成立する短縮と限界
### A. 実接行列の cE × rL 縮約：必要十分
`1≤a,b`, `r≤ab`。標点 m の二因子積の列を D=(x_t⊗y_t) とし、固定した r 個の相異なる行を P、補集合を Q とする。A=D|P、B=D|Q、Δ=det A。標点を P の単位積座標に置くと A=I なので Δ は零多項式でない。各点の固定座標 x_t(i₀),y_t(j₀) も零多項式ではない。マークの多項式環が整域なので、その積 H は非零。**ピボットの証人自体が座標ガードを満たす必要はない。** H の非消滅点があればよい。

各第三スライスの写像 π(s)=s_Q−BA⁻¹s_P は全射（s_P=0）、核は正確に D の像（t=A⁻¹s_P）。第三速度の像はこの核の c 直和。これを除いた第1/2速度を T とする。ガード上では、放射関係 Σᵢ x_t(i)[eᵢ⊗y_t]=0 と Σⱼ y_t(j)[x_t⊗eⱼ]=0 から標点ごとに固定 i₀,j₀ の2列を落とせる。残した列の Δ 倍の商行列を
`S_k = Δ T_{Q,k} − B adj(A) T_{P,k}`
とする。核の次元が cr なので元の階数は `cr+rank S`。全体に必要な列数は r(a+b−2)=rL、行数は c(ab−r)=cE、rL−cE は 0 以上 L+c 未満。

ある点で S が全行階数なら、商で持ち上げ、差を第三腕で持ち上げて元の全射を得る。この**十分方向では** Δ 非零は必要だが、落とした座標の非零は不要。逆に `ComplexSpan` の標点があると元行列の全階数小行列式が非零多項式。H との積は非零で、同じ点でピボット・ガード・全階数が成立する。したがって **`ComplexSpan ↔ ∃ m, H(m)≠0 ∧ Surjective S(m).mulVec`**。さらに S の最大小行列式が多項式として非零であることと同値。この証明は別標点の rank を足さない。複素点を生成した後、格子化は必ず元の二次接行列に戻す。S の次数で公式格子境界を変更しない。

**有限体ルートの短縮**：具体的な素数 p と整数標点について、まず Fp 上で非零 A と S の全射を証明し Fp の**元の**接行列を全射に戻す。その後 `complexSpan_of_mod_tangent` を適用。複素側の adjugate を計算せず、Fp→ℂ の写像も不要。Fp 側でも密な adjugate の列挙をせず、疎な商行列 W と `W D=0`、ポストピボット座標での右逆、核の次元だけで証明できる。`int_matrix_surjective_of_mod` を補助に使う。全域の E があるからといって S の全射は自動でない。

**非零小行列の簡潔な十分条件**：支持の完全マッチングが一意なら行列式の唯一の項が零でない。共通座標の重みで一意な最大重み置換を取れる場合も、先頭項の積が整域上で消えない。複数の最大重み置換がある場合は符号付き和が消えない証明が別途必要。行列 [[x,x],[x,x]] が反例なので、単なる matching の存在や同じラベルのコピーは不可。z を座標別に分ける案はスライス別の必要数（少なくとも c·ceil(E/L)≤r）で阻まれることがあるため全域経路から外す。

### B. 共通標点・読戻し：切断の代わりに縦結合と先頭項
任意の線形写像 D:U→V, B:U→W について、`(B,D)` が全射であることは、D が全射かつ `B(ker D)=W` と同値。下の目的値を D で取り、上の差を ker D で補えばよい。D の全射は省けない（D(t)=[t], B(t)=[1] で t=0 のみ成立する見かけ上の kernel coverage）。各受信先で実列への読戻しと縦結合の局所全射を証明すると、同じ変数環の非零小行列式の積で共通標点を得る。この方法は rational choice of kernel basis を使わず、CENTERED M4 と既存 149/151 の入口が利用できる。

**代数的な極限の置換**：行列 J(t) の列の有理線形結合に可逆な行操作を施し、各行を t の適切な整数冪で正規化した A(t) の項が t=0 で正則とする（表示した分母 q(0)≠0）。A の正方小行列式の定数項が非零なら、その分母を払った多項式は非零。すべての分母と t の積も零多項式でないので、共通の非消滅点を一つ選べば元の J に実際の全射証人が戻る。複数スケールは有限個の分母と小行列式に同じ操作を順に適用し、紙面の順序を交換しない。ある枝でこの等式が得られれば実・複素解析の極限や動く核の局所切断は不要。`lift_normalized_minor` の行正規化と、`Matrix.mulVec_mulVec` による実列結合の照合が移植ポイント。これは **BRAID のすべての具体的 A(t) を作った**という主張ではない。

### C. 微分が残る場合の最小出口
同じ実標点で接写像 J が full row rank 未満とし、実商上の障害から予算上限 U、同じブロックで構成した下限 L₀ を得る。最終に使うのは L₀>U の矛盾だけ。中間すべての exact rank を要求しない。ただし、hDense、実読戻し、固定側の jet と動く側の jet が同じベースから来ることを弱めてはいけない。
- ElevenCore: 直接枝では Gale、局所切断、支持微分は F。無限上側で直接 S の証人なし。B1 の不足は public pin と統合K。B2 の草稿の `∀ i, Z ≤ K i` は w=0 を強制し w>0 を閉じない。先に `ProjectiveThirdQuotient130.actual_arc_third_conormal` と actual fixed-pair Gale arc を使い、実配置での全開・実降下を証明する。未接続を generic surjectivity の名前で隠さない。
- CORE_FANS: 実 S を構成できた個別形式では 618/620/624/626/629 を import しない。構成がない無限域では 596 の hReal/hVert と同じ実商が必須。局所 fee の等式ではなく 206 に必要な下限だけを渡す。
- PROJECTIVE/UPPER47: actual contact を 142 や existing rank terminal から共有できる枝は再証明しない。hDense・支持・交差費用は枝の仕事。有限117系が actual S に接続すればその枝のみ支持微分を外す。
- largeFirst: 狭い数値条件で K の `pencil_grid39`、`balanced_grid40`、`strip_grid34` などを端点 iff に先に適用し、そこでの Fourier と actual-profile の証明を複製しない。残りだけ既存充電比較。特定幅の数学を無条件の縮約行列全射に置き換えたとはしない。

## 4. 将来の実装型：11個の新規実装契約を必須にしない
既存 `PaperRows` の型と分岐は互換のために残し、各欄の geometry を別個に実装しない。一つの `known` ディスパッチと三系統の証明器を使い、欠損の入口は必要な分岐にのみ。以下は提案名で、存在しない Lean 宣言ではない。`ReducedMark` 等を導入する前に既存 `ProjectedTangent` で満たせる endpoint のみに限定する。

| ファイル候補／正確な境界 | 後から実装する手順・依存 |
|---|---|
| **H3KnownRoutes**: `∀ {a b c : ℕ}, Strict a b c → V₂ a b c → GridSpan a b c (expected a b c)` | 一回の `cases`。証拠索引の exact gates、`complex_of_grid`、`grid_on_smaller_critical_plateau`。大量の schema imports をまとめない。`V₂` はこの論理和に入れた terminal だけを Lean 定義。実装は v1 の E0/F0/D2/D3/W/O0/B0/P0/C0/U0f/L0 の入口より前。 |
| **H3ReductionLinear**: `∀ {a b c r : ℕ} (m : Mark293 a b c r), PivotGood m → Function.Surjective (reduced m).mulVec → ComplexSpan a b c r` | `PivotGood m` は選んだ P の正方ピボットの `det ≠ 0`、`reduced` は §3A の行列で、Qを補集合、i₀/j₀ の2腕を除外。`Target`, `ProjectedTangent`, `ModularLift`。`LinearMap.mem_ker`, `LinearMap.mem_range`, `map_sub`, `Matrix.adjugate_mul`, `Matrix.mul_adjugate`, `RingHom.map_det`, `Matrix.mulVec_mulVec`。核と持上げだけを証明。必要十分の逆方向は数学確認用で、提出には順向きだけ。現行 `literal_span_iff293` は行/列転置を忘れない。 |
| **H3PhysicalCertificate**: `∀ g, Nonempty (ReceiverPolynomialCertificate roster next D y z g)` → `GridSpan a b c r` | 新規定理不要、`SplitGeneralReceiverOpen186.grid_of_receiver_polynomial_certificates`。局所 proof は readback と local rank、global proof は非零積。CENTERED の paired ではこの型に変換さえ不要、`Plan.grid_of_acceptance` 用の入力を直接構成。BRAID の column-combination には `OuterNearReceiverMinor54.lift_normalized_minor` の係数読み戻しを別の小モジュールに置く。 |
| **H3StructuralDispatch**: `∀ {a b c : ℕ}, Need P a b c → ¬Covered₂ a b c → … → GridSpan a b c (expected a b c)` | … は v1 の exact guard を保存（25–47等の境界を動かさない）。有限型タグに対し算術健全性と全域性を証明する。CENTERED は `Plan`、`Bank`、`PairBook` と cap/demand。BRAID は3タグと HALL/mixed、UPPER47は残る6族への split。各 geometry endpoint と算術 classifier を別 import にして、小さい証拠だけを渡す。 |
| **H3ActualObstruction**: 代表の WC は `∀ {a b c : ℕ}, Strict a b c → 13≤a → a≤24 → 600≤b → 2*L a b≤c+5 → 3*b<deficit a b c → (¬SpanAt a b c → CoreFanChargedObstruction206 a b c)` | `CoreFanGridTerminal206` に渡す exact 未完義務。残りの P0/E11/U0f/L0 の数値ガードと正確な外部型は v1 のまま。実 jet／実配置の hDense を一般化しても充足証明は個別。数学の未確定を `hActual` 引数に移しただけの endpoint は公式に出さない。 |
| **H3Assemble**: `RectangularH3.H3Exact` → 公式 target （定義的等価） | `PaperOrder126`, `ExactScopeAlignment`, `ReferenceExclusionsSlim136`（child の場合）と狭幅3欄。現行 proof graph の出入口は固定し、研究用 proof-generation のモジュールそのままの提出はしない。 |

**実装順序のゲート**：I. pin 台帳＋既存ゲートに対応する union と exact Cap、II. CENTERED paired の既存 Plan 受理系と上の物理縮約の最小実験（将来のみ）、III. BRAID と UPPER の構造 selector と実 readback を並列、IV. 十分にクローズした finite branches の端点再生、V. 無限の同一実記録の未接続を処理、VI. 根と提出形の継続的な小型化。将来の担当案は **証拠・被覆／縮約・finite／CENTERED／BRAID・共通特殊化／UPPER と実記録／公式パッケージ**。各組の担当はまだ変更していない。共通受信先と modular lift は一人が型を所有する。

## 5. 公式提出と7GiB前後の環境
2026-12-19時点の official main pin `9d7899da09e5482a3db161e9052164d51df76739`。公式の [lint.py](https://github.com/lefttosolve2/open-math-agents/blob/9d7899da09e5482a3db161e9052164d51df76739/tools/lint.py#L857-L909) は証明の原則512KiB、明示した exact-ID に限り上限4096KiB（[現行例外一覧](https://github.com/lefttosolve2/open-math-agents/blob/9d7899da09e5482a3db161e9052164d51df76739/tools/large_proofs.txt) に 0805.3777 なし）。親 reduction が第一 import、追加は Mathlib のみ。`check/eval/print` など別工程の診断コマンドは提出ファイルに混ぜない。 [check.sh](https://github.com/lefttosolve2/open-math-agents/blob/9d7899da09e5482a3db161e9052164d51df76739/tools/check.sh#L148) は依存1200s／proof 1800s を別に測り、対象定数と公理 `propext`, `Classical.choice`, `Quot.sound` を許す。`sorryAx`, `Lean.ofReduceBool`, `native_decide` 等を利用しない。 [batch workflow](https://github.com/lefttosolve2/open-math-agents/blob/9d7899da09e5482a3db161e9052164d51df76739/.github/workflows/batch-check.yml#L72-L86) は6G、[standalone retry](https://github.com/lefttosolve2/open-math-agents/blob/9d7899da09e5482a3db161e9052164d51df76739/tools/batch_check.sh#L548) の既定13G は通常容量の約束ではない。Lean v4.33.1、mathlib `0df444a360eaa60ab8c11dca51a86af692955474` は [公式 FormalConjectures pin](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json) を使用。

将来の提出前に小型の既存端点で、必要な推移依存を選び source flatten、UTF-8 byte 数・lint・親 compile・proof compile・独立 checker の wall/RSS を別に測る。メモリ節約のため同じ物理 gate を一体ビルドしない。現行の研究側 `check233` は制限を上げず各 module -j1 / -M3350 / flock / floor を維持。巨大 archive（item4 だけで Lean source 約5MB）は提出 DAG の大きさの測定ではない。512KiB に収まる主張は現段階ではできない。

既に受理済みの [R1/H1](https://github.com/lefttosolve2/open-math-agents/pull/255100) を再利用し、公式 H3.R1.H2 の proof/step を閉じる方をパッケージ第一候補とする。`R1.main : H1 → H2 → H3` が既存なので親に戻る。H2 は公式式の厳密領域から明示の4族だけを除いたもの。外部アーカイブや独自ライブラリ import は仮定しない。必要なら [新規公式 reduction の lint](https://github.com/lefttosolve2/open-math-agents/blob/9d7899da09e5482a3db161e9052164d51df76739/tools/lint.py#L1136-L1155) に沿い、2–4 本の実質的な独立仮説（各2000文字以下、別名への言い換えなし）に分割、成立を正式に検証してもらう。今回行ったのは規約照合だけ、ビルド・linter・受理試験・提出は行っていない。

## 6. 到達度
**確定**：旧履歴の公開 checkpoint を追加照合、実 terminal の追加、CENTERED paired の幾何再実装の削除、BRAID の分類限定、UPPER47 の算術＋幾何の分離、実接行列縮約の必要十分性、代数的特殊化への置換条件、提出条件。**未確定**：全既存 blob に対する定理型・公理・ログの機械的対応、未公開草稿の実行ログ、V 最大化、残る無限枝の実記録の数学、構造タグの全域カバーと読戻しの Lean、512KiBへの収まり。最小性、完全最適化、H3 の証明を主張しない。
