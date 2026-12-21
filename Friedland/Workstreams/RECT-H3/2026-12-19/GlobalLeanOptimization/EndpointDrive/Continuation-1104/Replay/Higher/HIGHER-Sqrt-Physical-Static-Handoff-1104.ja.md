# HIGHER: b≥350 の sqrt/no-discount 枝、静的出口の実記録 (11:04)

## 受理済みを再検査しない

`higher_sqrt_static_formula4_excluded1031` は厳格/独立とも合格済み。
`actual_case3a_formula4_at_native_point` の反対不等式との矛盾で
終わるため、動く Z や P の課金、非自明な hF は不要。
残る供給は真正な保持記録 hU と静的 hSchubert、同じ原最大 normal 点。

## 今回の真正入力のソース（未受理）

`HigherPrivateCoreFixedProjection1104.lean` は HIGHER §3 の「同じ P を
固定しても後続の一般像平面を取れる」を型にした。`higher_private_core_fixed_projection1104`
は物理空間 W の既指定 B-plane U が π:W→D₀ に onto なら F:Y₀→W を返し、
F は単射、range F=U、π∘F=P₀ である。P₀,π|U を実際に線型分裂し、
同じ D₀ と等次元の核同型で揃える。続く
`higher_private_initial_block_extend1104` は初回第三行 H の各私有ブロックが
ker(P₀) 上単射であれば、その同じ核への値を保った全次元 Fℓ を返す。
これを受理済み `higher_initial_pure_kernel_iff` と
`higher_initial_core_surjective` に直接入れられる。

`HigherRetainedSharedVectors1104.lean` は任意の目標 L-plane の組に対し、
すべての保持共有セルのパラメータを同時に選ぶ。交差セル (i,j) と (j,i) は
別セルで、各々に値はただ一つ。v(i,j) は Tᵢ∩Tⱼ に属し、同じ i の全共有値は
線型独立。証明は未指定の共有セルごとの帰納。両端の既選択セルの張る空間
の次元は 2k 以下、Tᵢ∩Tⱼ の次元は 2k より大。2つの真部分空間の合併は
全体でないことを x,y,x+y の選択で示す（基礎体が無限という仮定も不要）。
HIGHER §4 の対象は b≥350、k<0.11b、E<1.25L なので
2k<0.22b<0.75L<2L−E≤dim(Tᵢ∩Tⱼ)。この算術は今回 Lean 未実装。

初回の共有ベクトル厳格実行は依存パスに `h3-higher-0004/obj` がなく、
Lean は import 時点で終了した (0.183s)。補正後は共有 flock が占有され、
本体の厳格結果と独立結果はまだない。占有ロック、4,450,000 KiB、
Lean -j1 -M3350 を変更していない。既合格の再実行なし。

## 静的 hSchubert の実消費（追加の有限有理 Grassmann atlas 不要）

1. 目標として任意の独立な E×f normal frame を選び、その annihilator
   Tᵢ が L-plane となる。任意の非零 Schubert 障害多項式 Q は独立 frame
   の非零 open に当たる。ここは実記録に同じ frame が出ると仮定しない。
2. 上の共有セル構成の各 i の独立リストを Tᵢ の基底へ延長。追加の
   L−2(k−1) 本をその i の私有セルへ入れる。この数は
   (a−k)+(b−k) に正確に一致する。これで一つの目標保持記録から、所望の
   すべての Tᵢ が同時に出る。
3. 各 i の記録行列の L×L pivot をこの目標点で一つ選ぶ。汎用保持記録で、
   余因子による分母の共通化でその normal kernel frame を作る。目標点の
   もとの任意 frame に合わせる**固定**基底変換を各 i に掛けてから Q を
   代入。目標点で非零なので保持記録の非零多項式となる。生の native
   pullback を行う場合は以下の既合格 low-width 輸送を再利用する：
   `actual_reference_pivots_from_kernel_frame`,
   `actual_schubert_guard_of_physical_raw_reference`,
   `simultaneous_actual_normal_schubert_pullback`
   (いずれも `h3-spine-2247/` の同名ファイル近傍)。
4. 真正 hU をこの非零多項式にのみ適用。共通原ラベルの actual 戻しで
   normal frame を得て、`actual_case3a_schubert_at_literal_support` の
   `reach` を満たす。これは `k(L-w)s≤pH` を与える。有限有理旗 chart を
   一から形式化するより短い。静的 hSchubert 完了とはまだ言わない。

## hU の厳密な残り

- 固定原図は HIGHER §3, §4 sqrt（GitHub blob
  `9890c05652b4bcc9e78cf9b9b0622d22a3c0901d`）と既収録
  WIDTHFREE_SECOND §§1–3。最初の 2 私有 B-plane の直和と D₀、同じ
  P₀、第三行の上記 isomorphism を揃える。各後続行を二つの block
  difference に分解し、対応する実ラベルを (p₀=2k−3) 行で割り当てる。
  `higher_private_core_fixed_projection1104` で好きな一般 B-plane
  が取れるため、任意記録多項式の非零プルバックが first-three/chart
  上に存在する。差分の単純スペクトル open をその**同じ**原変数上で
  交差し、`higher_actual_edge_common_open` と
  `higher_one_block_product_basis` を同じ実端点表へ適用する。
- 任意の全記録多項式 Q(F,C) は、最初に C の非零係数となる F を同じ
  コア open で取る。残る C の非零多項式には既合格
  `higher_t0_obstruction_hit` を使用できる。
  `higher_zero_scalar_for_join`、共通三スロット、
  `higher_t0_same_quotient_kernel_basis` を一つの spare roster で
  合成し、全 kernel basis が真正 pure であることを確認する。
- 最後の literal 読戻しは既合格
  `SharedSpineScalarRawProductRoster.lean:21 scalar_physical_product_roster_raw_readback`
  に任せる。F,C 真正核を別の raw 径とは見なさない。
  原最大 normal、局所 w、全 outside minor、全原対 guard は、原 raw
  多項式 chart の同じ点に交差させる。許容ゲージは共有セルと各 Tᵢ を
  保存し、raw guard の数値そのものがゲージ不変とは仮定しない。

今回の全域 GridSpan または公式根の新合格、push、公式提出はない。
