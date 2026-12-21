# HIGHER / FIVECORE 10:15: 実配置の支持微分と最初の no-discount 枝

調査基準：`miracleyacchi-lab/open-math-research` の
`a3715976397b019def670ff2ec782719052c0f31`。以下の原稿・旧Leanのパスは
`Friedland/Workstreams/RECT-H3/` からの相対パス。公式提出や push は行っていない。

## 今回の受理済み入力と範囲

- `HigherLiteralBorderJet1015.lean`: (S=X(\ker M),Z=S^\perp) に対し、
  (dM(\ker M)\subseteq\operatorname{im}M) と
  (dM(v),0\in\operatorname{im}(M,X))（(v\in\ker M\cap\ker X)）
  から同じ変分空間の (dZ) を構成。代表 (z') と変動する双対lift (q') は
  (z'\circ X=Qz\circ dM+q'\circ M) を満たし、商像が一意。
- `HigherActualWordFlagJet1015.lean`: 同じ (x,y) と全半径積による商で
  (M(u)_{ij}=F_j(L_i u_i))、(X(u)=\sum_i L_i u_i) を使用。
  (L_i) は元の実対接線。全wordで消える実対変分の和の余空間であることを確認。
  (p=\sum_j c_jF_j\in Z) には (dZ(p)=[\sum_j c_j\,dF_j]_Z)。
  同一元配置・同一可動word上の一次適合であり、実曲線のrank guardは入力。
  厳格4.036秒・独立2.987秒。
- `HigherSqrtProperSupport1015.lean`: HIGHERのsqrt/no-discount範囲
  (b\ge65, a\le b, 2b<E, 4E<5L, (ab-E-1)L<c(E+1)) で (E<c)。
  半径の独立により商次元が実際に (E) なら (p\le E<c) なので、
  原稿の proper-support 恒等式を使って (Z=P)。この範囲では各点で同一なので、
  (Z) のために別の微分を構成する必要がない。厳格2.272秒・独立2.852秒。
- 既合格 09:41/09:59 の原対全順序対同時ガード、共有セルの両所有者読戻し、
  同一元商・同一 (Z) の全保持セル rank-nullity は凍結。元のraw多項式ガードは
  ゲージ前に交差させる。許容ゲージで保存するのは二対のrank条件であって、
  十分条件として選んだ特定多項式の値ではない。
- `HigherRankTangentPivotFactor1015.lean` は補助候補のみ（未検証）。

## 最初の sqrt/no-discount 無条件出口：残る正確な入力

(b\ge350, 2b<E, 4E<5L, f=E-L\ge10, L<f^2-2f) の厳格域で
(k=\lceil2\sqrt b\rceil)。既存の予約枠の算術と (C_1,C_2,C_3<k) は再検証不要。
(E<c) により proper support のみ。出口は追加仮定を残さない
`GridSpan a b c (expected a b c)`、その後に公式根への組み込み。

1. **真正 proper movement の下側**。(p=\dim P, H=E-p, s=\dim(P\cap K_i))、
   (w=p-s)、(m=\dim J_i)。同じ実記録の
   (M=\sum_i(P\cap K_i)\otimes J_i=\sum_i\mathbb C F_i\otimes J_i) に
   `r*m = ν+σ+(c-p)*H+finrank M` を供給する。
   (w) 実ラベルから取る (C_0) が全outside (P_i) と相補、
   outside (J_i) は (S=P^\perp) を張り、各接触テンソルが同じ (M) に入る
   ことを同時rank-openの同一配置で読む。これが
   既合格 `same_contact_flag_lower`（`SharedSpineSameFlag.lean:14`）への入力。
   (sH+wm\le\dim M) を得れば既合格
   `proper_movement_of_contact_dimensions`（`SharedSpineExactMovement.lean:9`）
   が strict scalar movement を与える。外乱 (Z) を動かす前提とは別。
2. **真正 `hU`**。正規化実記録の先頭3私有行の同じ (E)-次元商での全射と、
   2行の私有像の一般次元（(\min(E,2B))）、元の全マーク付き (t=0)
   スカラ基底・割当・補正純積を同じ (F,C) で作り、
   許容される行再標定と共通商座標を含めた全記録の支配性を供給する。
   既合格の非零小行列・負荷読戻しは固定コア上での実スロット。
   固定 (F) の実現から (F,C) の全域支配性は直ちに出ない。
   原始pairの独立radial minorと全順序対ガードを真正の欠損rank stratum上で交差。
   `finite_fibre_chart_bound88` の (U) は、無関係な独立Gr多様体の積ではなく、
   これらの真正旗を持つ支配的な同一記録ベース。
3. **真正 `hvelocity` → `hF`（独立の (dZ) は不要）**。この範囲では
   (Z=P)。固定すべきものは (x,y)・全半径商・その (K_i)・記録 (x\in U)。
   Gale行列と同一右核のwordだけを動かす。実liftの階数は
   (q=\nu+rw-cp\)，実支持pivot座標で同じ階数を読む。
   その像から (q) 個の独立座標を選び、全 (K_i\cap P) のrankと実mark条件を
   保つ一つのゲートに曲線を制限し、`actual_gale_selected_density94` の
   `hvel` を供給する。必要な下流型は
   `∀ x ∈ U, ∃ k, PolynomialDense88 {y : B → ℂ | Sum.elim x y ∈ T k}`。
   (B) は実支持の選択座標（階数0なら空）、(T_k) は同一実記録の
   Gale/word chartと同じ (P=Z, P\cap K_i) を持つこと。
   旧94の密度はGale則・support max・pivotを追うが、実記録のflag rank-open
   まで同時に読めることをここで供給する。通常の (P) 座標のrank証明だけでは空欄。
4. **動く旗のファイバー上界**。固定旗では共有・単独セルの合計が (kLg)
   （この枝で (g=s)；保持セルの個数を (k(a+b-k-1))、共有の追加を
   (k(k-1)) と数える）。外旗と内旗のchartパラメータ
   (pH+kg(p-g)=pH+kgw) を戻す。したがって固定記録で動ける旗の次元は
   高々 (pH-k(L-w)g)。固定旗のrank-nullityだけをこの上界と取り違えない。
   既知の proper scalar contradiction と原接行列の非零小行列→整数格子を消費。

## 全支持側だけに残る実rank/pivot入力

(c>L) かつ (p=c) なら (s=c-w>1) のときの真正同一商の
(\sum B_i=\sum J_i) を供給してから、border annihilatorを元の (Z) と同定。
各実 `WordVelocity133` を同じ係数配置の正則arcにし、共通分母 (d(0)=1)、
元wordの多項式分子 (N) の一次係数を (dF+d_1F) と読む。
行列分子は (M(N)) と **([M(N);dX])**。後者で (X) のままでは
共通分母を掛けた物理行列にならない。各分子で0におけるrankサイズのpivot
(P_0) を選び、同一arcのrankが上がらないことを供給。
(q=\det(P_0(t))), (U)=選択列, (V=\operatorname{adj}(P_0(t)))×選択行
とすれば (qM=UV)（非零pivot上で示して多項式延長）。
0係数で (U_0) injective、(V_0) onto、
(dM(\ker M)\subseteq\operatorname{im}M) と
((dM(v),0)\in\operatorname{im}(M,X)) を供給する。
これらが今回の二つの厳格・独立済み実jetへの残入力。
支持側の `support_motion_readout133` が返す (dP) を
`Submodule.factor` で商に移すと今回の (dZ|_P) に一致する。
`higher_flag_motion_quotient_budget142` でrank差を引くが、全支持では (Z=P)
としない。ここにも別途真正の記録支配とファイバー上界が必要。

## 原稿・旧Leanの固定参照

| 内容 | パスと行 | 固定 Git blob |
| --- | --- | --- |
| 同一固定対の movement・全幅の物理記録・sqrt選択 | `2026-12-16/five-rows-and-third-width/HIGHER.md:13–40,77–116,118–136` | `9890c05652b4bcc9e78cf9b9b0622d22a3c0901d` |
| no-discount と正規化・元のスカラ予備 | `2026-12-16/full-second-width-and-small-axis-closure/WIDTHFREE_SECOND.md:11–34,36–85` | `257187d550ee953cfcfcd53a3c14ea302a43a0de` |
| proper contact の実次元等式・実ラベル下界 | `2026-12-16/effective-finite-box/EFFECTIVE_OUTER.md:25–35` | `78c0bbd3de80e85e0a5e0ad8d3474e397ba1fe2f` |
| 共通radicalと接触テンソルの置換 | `2026-12-15/uniform-high-rank-contact/PROOF.md:24–38` | `5d0a8fe4574c7d449a8cd71b9898666892559eee` |
| 実lift空間、固定対の support rank | `2026-12-15/uniform-gale-rank-four-exclusion/HIGHER_RANK.md:11–29` | `4253d426058ede1f9f8f37cc5ad66753dee56da5` |
| proper (Z=P)、full (\sum B_i) の出入口 | `2026-12-16/affine-fiber-and-split-global-ranks/CONTACT_FLAG.md:9–15` | `be82f9a04a2e984fa8fb8f01ec59685d0fbcef95` |
| full の (s>1) 読み戻し | `2026-12-15/non-equality-routing-and-bounded-obstructions/CONTACT_REFINEMENTS.md:47–56` | `c8dd8e3d1f0d482fab253bf9bdd0e76808cc32a8` |
| proper charged scalar 条件 | `2026-12-16/half-anchor-width-free/CHARGED_SCHUBERT.md:9–54` | `41bb82d1f6aee65b7ec7dcd90ec3c99fe2637c8c` |
| support chart rank | `2026-12-17/LeanWave95Bridge/PaperGalePhysicalMotion95.lean:14` | `07ca52006707af722763eeb82609f99891a1af51` |
| real Gale の選択座標密度 | `2026-12-17/LeanWave94/PaperGaleSelectedDensity94.lean:13` | `07e00367414e6cf8a2e89a1d92eb0f56cb2157d4` |
| 有限fibresのhU/hF/chart消費 | `2026-12-17/LeanWave88/PaperFibreChartBound88.lean:13` | `3bd67e1c2a497998798dfed819660300799c1dd5` |
| 物理的な (dP,dZ) 商のrank費用 | `2026-12-18/PaperProofFromH3-ActualBottlenecks/Checked/HigherFlagMovement142.lean:34` | `ae08ed8ff3bafb754a8ad9a5297dcc96f1c82edb` |

現時点で上記のどちらの経路も公式 `GridSpan` 出口ではない。
