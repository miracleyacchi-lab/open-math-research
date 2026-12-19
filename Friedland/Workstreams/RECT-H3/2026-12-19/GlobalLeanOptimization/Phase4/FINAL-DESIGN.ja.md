# 長方形H3：最終設計 第4版
2026-12-19 JST。**設計段階の出口を固定する。H3 の数学・Lean 証明の完了とは別。** 新規 Lean 実装・担当変更・公式提出・PR 作成は行っていない。第3版の証明構造は維持。今後は A/B の実装と C の研究を承認後に並列化し、未取得資料だけを理由に A/B を止めない。

## 1. 根と最小実装
研究は `Backwards107.literal_h3_iff_paperRows` → 狭幅3欄＋既存端点の合併＋同じ臨界階数区間の右端＋実証明。既知領域を除いてから新しい Cap を作らない。公式包装は既受理 R1/H1 を使う child（この H3 の4族を除いた H2。別の長方形H2ではない）。`literal_child_iff_paperRows` と `reference_h3_iff_child_slim136` から根へ。第3版の [正確な10欄の型と主要定理型](https://github.com/miracleyacchi-lab/open-math-research/blob/7b2f0ad3c384e0f4f6df2bd4f157a6d9a58fa905/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/Phase3/TYPES-v3.ja.md) が実装仕様。新しい抽象型を作って既存欄を置き換えない。

有限体の実列証明の出口は既存 `ProjectedLift.surjective_of_projected_and_kernel`, `ProjectedTangent.grid_of_mod_projected_tangent`, 小さい法では `SmallModGrid.grid_of_mod_projected_tangent_of_modulus_le`。疎な pivot/Schur または W D=0 と [U;W] の単射性の**どちらか**。第3版 §2 の証明を使い、Fpで実接行列に戻してから ℂ に持ち上げる。必要十分性の逆方向や adjugate 計算器は最終依存から除外する。

## 2. CENTERED：算術受理と実配置を分離
二パケット枝は `CenteredCyclicNumeric` の `RectangularH3.Centered.FloorRoster.Plan.grid_of_numerical_masks` を採用。Round/Bank/PairBook と実標点、同一標点の局所全射、GridSpan は既存出力。未知の物理 rank 証明を一件ずつ作る課題ではない。

**一様な決定的プラン**：a,b,c を canonical filter に通し、r を固定。Mᵢ=⌊(i+1)r/a⌋−⌊ir/a⌋、Kᵢ=b−Mᵢ、dᵢ=Mᵢ−Kᵢ₊₁、e_g=c−M_g−M_(g−1)、X_g=K_g e_g−(r−M_g−M_(g−1))。全て添字は巡回。next=succ、donor i の primary/secondary は i+2/i+3。Tᵢ=Mᵢdᵢ、σ=ΣT−ΣX、ε_g=⌊(g+1)σ/a⌋−⌊gσ/a⌋。Uᵢを Tᵢ−X_(i+2)−ε_(i+2) の累積とし、λ=⌊(minᵢ(Tᵢ−Uᵢ)−minᵢUᵢ)/2⌋、yᵢ=Uᵢ+λ。Σ差=0 なので最後の U は0、巡回差の境界も成立。**demand** は Tᵢ−yᵢ+y_(i−1)=X_(i+2)+ε_(i+2)≥X_(i+2)。X が負の場合は実配送が非負なので ℕ に移した下限 max(0,X) も満たす。Nat の差とは別にこの整数等式を使う。

**マスク生成と soundness**：pin 付き `centered.py` と `CenteredPaperChoice.paperMask`。q=min(d,M−d−1) から parity の1条件だけで q を減らす。k=M−q。core token j<d の重みは k+d−1−2j、tail token k+j (j<q) は d+q−1−2j。実評価 v に現れる回数は core が d−j（自身）と k−1−j（後続）、tail が d−j と q−1−j。従って選択重みは secondary の実配送数、合計は M·d。これは `CenteredMaskWeight.rawPick/rawColor` の位置の数え上げであり、重みだけの仮想配置ではない。forced token（先頭0, kが存在する場合）を中立候補から外して debit を引き、同じ token を二度使わない。free を重み・位置の辞書順で並べ、ビット集合を `R_{j+1}=R_j ∪ (R_j+w_j)` と更新。帰納法により R_j は最初 j token の全到達和。逆順に prefix で到達できない場合だけ token を採用すれば、各段で到達可能性を保ち、最後 need=0。候補マスクの実テストとの対応は `Plan.paint_agrees`・`rawColor_eq`・`weight_eq`。

**隣接容量を別に検査**：受信先 g に届く i=g−2, j=g−3 の実 secondary 数列を降順 z,w とし、長さ m,n。primary は右寄せの d_i+1−z、secondary は左寄せの 1+w。各単独 load≤K_g を満たした後、重なる位置だけで
```text
∀ 0≤h<max(0,m+n−e_g), d_i+2+w[e_g−m+h] ≤ K_g+z[h]
```
が**必要十分**。証明：位置 e_g−m+h の primary と secondary の和を書き下す。重ならない位置は単独上限だけ。これは反対順ペアでの cap、そして既存 `CenteredHistogram.opposite_iff` により `grid_of_numerical_masks` の paddedCount cap と同値。到達可能性・合計 demand・単独上限ではこの不等式を代用しない。

**有限の全域性の検証方法**：同梱 `check_centered_acceptance.py` は固定ハッシュの candidate generator を使うが、分類を strict c の全範囲と閾値不等式で独立に再列挙し、Plan fields、forced/free、実 rawColor、配送、上記 overlap を別に照合する。出力のハッシュは補助。Lean で実装するときは (a) 列挙範囲・canonical filter の健全性／完全性、(b) candidate selector の受理（false の場合に未検証として失敗）、(c) accepted plan→GridSpan を分ける。算術 Cnum の結果を Lean の公理に変えない。既存886点を先に除外すると対象残差は27,449以下。全体を再生する方が端点886の正規化による取り違えを検出しやすいため、独立再生は28,335全体で行う。全証明を一つの巨大 decide にしない。

**他枝**：4,495 Hall-negative のうち CanonicalPrimary が当たる117を優先候補（端点の pin を確認後 A）。残りは余白 h=2/3 の整数フローを証明書化し、counts→実 `SlotMap`（`CenteredBudget149.grid_of_unguarded_paper_budgets`）の anchored packet readback が必要。普通の Hall の存在定理だけで物理列は出ない。259,730 canonical は2,798等号、2,081 sliced、174,350広い厳密層、80,501薄い厳密層の第2版分類。`Packet.canonical_gate` と `Boundary.Matching.grid_of_matching_budget` を先に適用（canonicalでそれぞれの該当範囲と重複を照合）。薄い層の G28 の affine 端点、広い層の WIDE の rank-one 実現を共通化。薄い u≤5 をこの枝の依存から除外。紙面構成がある部分と、all-format の decoder/readback を未確認な部分は未証明表に分ける。
 
## 3. BRAID：実退化の接続を明示
三型に共通して J は元の実接線作用（`ProjectedTangent.tangentMatrix`）。標点の第一因子は `x_hv=e_h+δ(U_hv e_{h+1}+θΣ_g V_hvg e_g)`。同一 donor u,v の第3腕（u のペアを z_v 軸へ）から v の第2腕（y_u 方向）を引いた列は (x_hu−x_hv)⊗y_hu⊗z_hv。δ(U_hu−U_hv) で割ると FIRST_GAP の正確な実列結合。W_h の係数で和を取り、θ を持つ方向は θ=0 の**前**に割る。δ/θ/ε/ρ を変更せず順に正規化。元のピボット列・通常列・補完列も同じ J の列である。

**スロット部分空間で hzero を得る**：各受信先 g を固定し own/incoming の Z pivot を固定。前景ラベル（衛星・重なり・parity・駐車）の z を、同じ affine slice `Q_g z=e_slot` に置く。各抽出行の第三因子はその評価ラベルの Q_g z なので、前景群 C_rows は U_g⊗S_g に入る。これは**この slice 上の等式**であって、ambient open に等式が残ると主張しない。i 側 main core の評価ラベルと他 donor の普通ラベルは前景に非該当、自由にできる。slot 内の局所係数独立性と、core の quotient 上の必要下限はこの同じ slice 上の非空開。先にその積を取る。両者の証人点が異なってよいのは非零多項式を示す段階だけ。
 
**三型の接着**：i 側 core の通常 pᵢ行＋primary pᵢdᵢ行を L_rows。前景 C_rows は通常 (Mᵢ−pᵢ)+Mⱼ、微分 (Mᵢdᵢ−yᵢ)−pᵢdᵢ+yⱼ。残る他 donor の通常 N_rows は N_g−Mᵢ−Mⱼ。総数 K_gℓ_g+σ_g。parking/full は駐車の実 slot を消した後も pⱼ−(K_g−dⱼ−1)≥dⱼ 本の core（BRAID_WINDOW (4)）を使って混合係数の独立を保つ。nonparking/full は追加枠を使い CUBEROOT の full 入口。nonparking/embedded は同一コア証人の min(K_g,pᵢ−3) 埋込。予約枠を取った商で L_rows の損失≤σ_g なら、N_rows の未使用実ラベルの第2/3因子を真の積ベクトルとして順に選び全射まで補う。使ったラベルを別の N に複製しない。
 
**J,C,L,N からの代数的出力**：実列結合 Ccoef の各列は上の exact arm 差、係数平面の圧縮列、最終に選んだ通常列。基底変換・行演算と分母を払う行スケールを Lop。可逆な再添字・行列積により選んだ正方圧縮 M の各行の正規化を `Lop*M = diag(X^order) Ncoef` と記録。最後の residue で C/L/N の全射から非零な正方小行列を選び hzero とする。 Laurent の各段は k[X]_(X) の剰余写像、ゼロ有理関数は非零に特殊化しない。従って各段の非零小行列式を逆向きに伝え、pole と分子の非消滅を合わせて生の標点の証人へ。各受信先の slice 点が ambient 上の非零分子を示すので、**ambient では非零条件だけ**を全 g で交差させる。最終格子化は J から。
 
ここで完成したのは、既存の数値 gate と CUBEROOT の実下限を受けた **同一スロット slice での非零証人から共通 ambient 標点へ戻す接続**。全区間ごとに実 Ccoef の係数を型に落としたわけでも、全 CUBEROOT 入力を再証明したわけでもない。hrows の実係数表、特に ε/ρ の群・parity の具体的抽出および full/embedded での exact minor の型一致が残る。`OuterNearReceiverMinor54.lift_normalized_minor` の Hzero を arithmetic interval の成立だけから約束しない。HALL/MIX の別出口は既存のまま。

## 4. 同じ実配置を使う共通終端：新たに閉じた数学
`physical_pointwise_rank_upper566` と `higher_pointwise_comparison_of_actual_charge143` をそのまま終端とする。 `range R⊆range motion`, `range dZ⊆flag(ker motion)` から rank-nullity。共通化はこの線形代数まで。各枝の actual record、物理変分、署名のある費用の型を同一に見せかけない。

**CORE_FANS の hVert の因子化（数学として完成）**：V を実ペア空間、R を放射空間、W=R^⊥、Z⊂W を実外側旗とする。N:V→Y の核が R で全射なので φ=N* は Y*≃W。Z_Y=φ⁻¹Z として j:Y*/Z_Y→V*/Z,[ℓ]↦[φℓ] を取る。定義と単射は φℓ∈Z ⇔ ℓ∈Z_Y。558 と629の同じ seed,Q を使い、任意の速度 u と z=φℓ∈Z に対し、629が許す実断面の微分 δℓ の境界残差は558の特徴付けにより dZ(u)(z)=j([δℓ])。従って dZ の各値は im j に入り、値域制限と j の逆で一意な線形因子。同じ値を持つ全断面に独立で、合成の単射性から rank が等しい。595の座標変換でこれを πA に戻す。**597に仮定として渡されていた因子の存在はここで示した**ので、別々に選んだ曲線は不要。実装時は629の外側に613の rational p/q と q(0)≠0 を残し、曲線の連続性から618を適用。629の公開結論だけから continuity を推測しない。620/626/577 で hVert の所有セルを同じ基点で評価する。

hReal の同一基点は614の joint raw open＋615の基底。599/619/622で記録微分方向の真の断面を取り、618→620→624。正準高さと b≥600 の範囲での接続。hReal/hVert を 596 の exact consumer へ渡せるかは同じ標識・正規化を一度照合し、低接触・別高さの残りは独立に C。hVert の因子化を閉じたことは、全域の充電障害の排除ではない。

**PROJECTIVE の適用142（数学として完成、数値箱の入力別）**：108の QuotasP/CapacityP から hY,hDense。基点を293の最大接階数 d の欠損点とし hRank,b.good d を供給。c>L が hLong、d<abc≤r(L+c) より d+2r<r(a+b+c) が hDef、`strict_screen_room132` が hOutside。H=Anchor k の濃度 k、外部濃度 ab−E−k=r−k、物理商 E。従って `(H⊕R)⊕Fin E` と Rim はともに ab、`Fintype.equivOfCardEq`。同じ選択ラベルで 142 に渡す。実欠損点を別に稠密と仮定しない。

固定記録ファイバーは次のように短縮できる。各非零記録テストを141で真の階数・ピボット条件と交差し、当該実点の marks、物理商、ゲージを固定。正則な有理 Gale 曲線の独立な dZ 出力座標を選ぶ。その d 個の移動が全射なら、任意の非零多項式の base 周りの最低非零同次部分を消さない速度があり、当該曲線上でテスト非零。従って Chevalley を要しない。ただし finite-fibre registry の座標当て、各箱の `QuotasP/CapacityP`、小接触の simultaneous lift、費用不等式は C として個別に残す。すべての記録で同じ pivot と出力座標を要求しない。

**UPPER47 の HIGHER 記録の局所全射を構成**：一ブロックの遷移を `A(S,λ)=S diag(λ) S⁻¹` とパラメータ化。S=I、λᵢを相異なる整数とし、一次係数は対角 Δλᵢ、非対角 (λⱼ−λᵢ)ΔSᵢⱼ。任意の行列を明示的に持ち上げられる。S の各列がそれ自身の固有ベクトルで実 rank-one ラベルを与えるため「一般行列の固有ベクトルが正則に変わる」を使わない。独立遷移ブロックごとに別 S,λ で積の record 微分も全射。`higherFirstBase_products216`, `higherEndpoints_products216`, `higherOneBlockAllProducts212`, `higherAllProducts_path213` の実 kernel 構成を保持し、任意核心・reserve・複数 terminal の raw chart への readback は C。MARKED と共有するのは `566/143`、同じセルを1度数える実変分と min(ΔD,ΔP)。117順序系の F₁₀₀₉ の証明書は source unmarked columns 上の正しい方程式の kernel をチェックし、unreduced N の単射を持ち上げる（`raw_ordered_injective157` の形）。marked 全列を含める旧 `unselectedCore157` はそのまま使わない。標的にすべての radial が入るフレームの証明は `lift_modular_core_frame157` を活用。geometry を終えたとはしない。

**INTEGER_CONTACT の独立短縮**：全て ℤ とする。w*=L−m、δ* を paper の切断上限、α=(c−L)+δ*>0、N=r m−1−σ−(m−δ*)(E−w*)。真の不等式の左辺 `g(m−δ)+(c−w)H` に δ を δ* とし、w を w* とする際は g=E−H−w を代入した **和全体** の単調性（傾き −(m−δ*)−H）を使う。これで αH≤N。検証は `E−1≤Hcap ∨ N<(Hcap+1)α` のいずれかだけ。H≤E−1 と α>0 を使って H≤Hcap、floor/custom search 不要。Hcap<m は即矛盾。残りは paper の選択と Hessian の証明書を検証する。一般の Grassmann 固有性の代わりに、generic 点と balanced specialization を結ぶ1変数の有理フレームを用い、消失次数最小の正方最大小行列で pivot 正規化。Cramer により全 entries 正則で極限の pivot は I、結合行列の rank 上限は消える小行列式の恒等式から t=0 に伝わる。balanced graph の実現と実 Hessian の witness、GENERIC B-plane 圧力は依然その枝の C。`CONCENTRATION` は実 packed owner と縮約全射の別構成。hDense や566の入力を無理に課さない。
 
## 5. 残存監査：A/B/C/D はユーザー指定の区別
A=検証済みの端点の再利用のみ（仮定が実際に揃うとき）。B=数学の証明があり Lean が残る。C=数学の証明が未完成または同じ実領域で未確定。D=最終依存から除外。条件つきの既存定理の「定理本体が A」と「その仮定の全域成立が A」は別。

| 枝 | A/B（今後の着手を止めない） | C（未証明の出口・障害） |
|---|---|---|
| firstAxes | `FirstAxesTerminal127.firstAxesCell_iff_offTerminal127` と terminal GridSpan、a=4全域と既存 short/catalog は A。a=12の `TWELVE` の実紙面の再生済み有限部は B。 | 他軸の長軸の実構成、SIX_ONE の同一 receiver readback、E11終端。既存 `PaperRows.firstAxes` の厳密域で証明する。 |
| early | 既存 short/対角・第三ギャップの GridSpan 端点、「ThirdThinFamily109.third_gap_thin_family_grid109」k≥6 の軸 (5k,20k−2,25k−1) も既存Kログ。 | 一般薄枝の残差、奇数両軸の対角、第1/2/4ギャップの未覆域。既存試験点の rank を全域へ外挿しない。 |
| smallDeficit | `SmallDeficit87.exact_split` を A に再利用。E≤L+1 の独立ログと E≤L+6 の strict ログは区別。THIRD の境界算術と既知の証人は B/A。 | `LongSecond` と `LongThird` の実切断・dual record。THIRD 紙面の合同や数値条件から同一チャートへの読み戻しが要る。 |
| smallWide | actual `SmallWide.CheckedCatalog148.explicitPureGrid148` と near `grid_of_fastShift148` の該当入力は再利用。 | b≥600上側の実 charge（第3版 WC 型のまま）、低接触と別高さ、下側の未証明 roster。scalar seam inequality を GridSpan としない。 |
| outer | b≤3(c−L) の `LINEAR_MIXED` の既存構成を B として照合。`OuterNearReceiverFrame59.corrected_onto_of_no_relation` までの局所は A。 | 3(c−L)<b の全幅で同じ実 receiver の証明、SEVEN/EIGHT 実台帳から端点への接続。`OUTER-TAIL` の q′≥150 を持ち込まない。 |
| largeFirst | `pencil_grid39, balanced_grid40, strip_grid34, horizon_grid36` と global arithmetic gates の真の端点を先行。 | 幅・欠損で残る FORTYEIGHT/Fourier の actual-profile。旧誤不等式を使わず、max-rank point の実 readback と同じ charge。 |
| CENTERED | 886 の実端点 A。paired の具体的プラン、独立整数受理、nested geometry の既存終端を使う finite certificate 経路は B。 | Hall 4,495と canonical 259,730 の実割当の全域移送は未照合。analytic な一様 cap は B の必須ではない。 |
| BRAID | §3 の接続は B、既存 rank/normalized minor は該当入力で A。 | 実抽出 hrows と hzero の各構成での端点、HALL/MIX の適用の漏れ。分類だけではカバーしない。 |
| PROJECTIVE | 108→142、φ/枠と最大 rank の適用部分は A/B。 | QuotasP/CapacityP の全箱 selector、固定実記録の全費用、lift-independent 小接触。 |
| UPPER47 | global 4端点、566/143、signed cap と特殊化の一般 lemma は A/B。 | HIGHER/MARKED の raw actual frame、INTEGER_CONTACT の実平衡グラフと Hessian、CONCENTRATION の実 packed rank。 |

**D**：generic rank 等式の別証明、上端等号、旧20欄、狭幅3欄や公式H1の再実装、縮約の逆定理、複素 adjugate 計算、固定支持全射、実点すべてに一個の frame を強要、Grassmann 固有性、一般スペクトルの選択理論、到達量の探索最適性、pairedの各形式の rank 再計算、BRAIDの採用 dispatcher にない separate-core、CENTERED の u≤5 thin、同じ floor/ceil 個数の順序探索（再計数で効果なし）。必要な以外の解析 import を最終 proof に残さない。

## 6. 最短の B 実装：生成器を検証する必要はない
算術の受理条件を完全に検査すれば、`paperMask` がその候補を「なぜ」生成したかを証明しなくてもよい。数学の構成は§2、実装は (q_i,mask_i) の実配列を未信頼入力として、raw weight、配送、capacity、正確な有限範囲を検査して `Plan.grid_of_numerical_masks` へ至る。出力のハッシュは完全性の証明にしない。データを外部ファイルの結果のまま信じず、Lean checker の実計算にかける。
 
capacity の効率化：重なり位置の昇順荷重 A と降順荷重 B に対し、区間 [lo,hi] のすべての和は `A[hi]+B[shift+lo]` 以下。従ってこの一点が K 以下なら区間全てが適合。通らなければ二分すると、個別の真の区間は singleton で必ず通る。受理の健全性は長さ帰納法で、coverage は隣接二子の範囲の和。これを checker にすれば、マスク到達探索・中点式の一般範囲証明・dyadic partition の生成コードは公式 proof の論理依存に不要。prefix の raw decoder は、同じ segment の bit=0 が「前の1の数」、bit=1 が「d−前の0の数」なので、前者は昇順、後者は降順。該当 segment 内の1の数は両者の境界になる。segment を merge するとソートの実装も簡略化できるが、性能不足が測定されたときだけ使う。

有限被覆の候補を省略せずに表す正確な**論理契約**（記法は固定 Target.lean に合わせ、これは実装していない宣言の型）：
```lean
-- CanonicalNegativePaired は記号名に仮定を隠さない
def CanonicalNegativePaired (a b c : ℕ) : Prop :=
  Strict a b c ∧ 25 ≤ a ∧ a ≤ 47 ∧ b < 4*a ∧
  L a b + 5 ≤ c ∧ c + 6 ≤ 2*L a b ∧
  2*(a-7)*(L a b) < (c-L a b)*(c-L a b+a+3) ∧
  ∃ u : ℕ, 1 ≤ u ∧ u ≤ a ∧ u*(L a b+1-u) ≤ deficit a b c ∧
    deficit a b c < (u+1)*(L a b-u) ∧ u*(L a b) < deficit a b c

-- 後から実装する出口。上記有限証明書の反映＋既存 Plan 定理の組合せ
-- ∀ {a b c : ℕ}, CanonicalNegativePaired a b c →
--   GridSpan a b c (expected a b c)
```
coverage の列挙 `List.range 23`, `List.range (3*a)`, `List.range (L a b-10)` は `a=25+u, b=a+v, c=L+5+w`。逆向きの添字は a−25、b−a、c−(L+5)。strict ordering、上端除外と exact filter の正当性を証明し、数が一致しただけでは完了にしない。新規 proof の出口はこの有限終端、数値の検査 soundness、既存 `CenteredCyclicNumeric` への数値等式の3個の**責務**（Lean宣言が3個という意味ではない）。

## 7. 作業量の比較と終了判定
| 指標 | 素朴な計画 | 採用する計画・確認できた削減 |
|---|---|---|
| 公式出口の分割 | 旧13欄を個別完成 | 狭幅3はそのまま、現行の10欄を薄いアダプタとして保存。実装所有は6タスク。Cは必要な数学の単位に分離。 |
| CENTERED paired | 28,335形式に新しい幾何・階数証人 | 幾何終端は1つの既存 consumer。886点は既存終端。全28,335形式の純整数受理再生を追試可能。重複部24,565,863比較は dyadic の799,716受理上界（826,506試行、10,599 singleton）まで圧縮した測定。所要Lean時間は未測定。 |
| BRAID | 993,694区間毎の接行列 | 共有する一つの列接着と三族の実 rank に集約。区間を数えて幾何の証明を不要にしない。separate-core は選択された分類で不要。 |
| UPPER47 | 1,699,694右端の個別処理 | 第2版の4構成ゲート後 1,612,600候補右端。実幾何を6族へ分け、HIGHER/MARKEDで既存566/143を共有。値は形式数で新規Lean宣言数ではない。 |
| 支持・接触 | 毎回新規の局所切断・dominance・rank bound | Eleven の普通リフトと核曲線、PROJECTIVE hDense、CORE_FANS hVert 因子、HIGHER 遷移の局所微分を既存結果と数学的短縮へ。未知の実 chart は依然C。 |
| 提出 | 巨大研究 import をそのまま | childにつなぐ本番宣言の推移だけ抽出。小法pの経路の素の抽出は約9,049B（証明書・ラッパー・importを含まない）で補間を外せる場合あり。512KiB・1200秒・1800秒は満足を未測定。 |
 
**これで設計段階を終了する**。理由は、構造の選択、即着手可能な A/B の入口、残る C の正確な分離、D の除外、検証・公式包装、担当別の出口を固定したため。曖昧な C を「すでに証明」として埋めない。CENTERED の全ての他枝、BRAID の各地の raw 抽出、Eleven の実支持・記録、CORE_FANS/PROJECTIVE/UPPER47 の残る物理的費用、他の無限枝には C がある。数学的に有効な一様証明が得られた時だけ該当 C を B に昇格する。ユーザー確認までは全実装・担当変更・提出を停止する。
