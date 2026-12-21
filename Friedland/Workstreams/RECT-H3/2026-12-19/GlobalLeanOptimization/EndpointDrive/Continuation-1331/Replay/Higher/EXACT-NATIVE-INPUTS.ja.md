# HIGHER sqrt/no-discount: 真正 raw 点の供給

今回の検査に新しい Lean リプレイはない。以下は厳密な入力の切り分けであって、証明済み hU・公式除外ではない。

## raw pair で証明する唯一の未供給幾何

対象 Q は予算違反 pH < k(m+j)s から `higher_static_core_obstruction1312` が選ぶ一つの非零多項式。次数や全記録の任意点への到達性は不要。原pair変数 Z₂=(Fin r×Fin a)⊕(Fin r×Fin b)、選択ラベル s、各原normal constraintのpivot er/ec、共通座標 C に対し、まず一つの真正純積核配置で eval((C.submatrix id ec)*A) Q ≠ 0 を出す。Aはその配置の rawPairNormalConstraint の核フレーム。ここでは実第三軸や最大余法線 N の証人を同じ特殊化で構成する必要はない。

1. `higher_retained_schubert_reach1139` の retained pullback は抽象保持セル環上。既合格 `higher_actual_private_rank_point1248` における rank 2B/2B/2B/E の固定minorを、**同じ retained セル変数**への選択行・列写像で移す。元の配置の保持半セルを直接変数とするので shared crosses は1変数/セル。非零積から Q' と全 private minors を満たす記録を選ぶ。選択列の有限ラベル同型と dim D₀=E−2B の整数証明はまだ Lean 未供給。
2. 選択した記録の最初の水平2行の像 V₁,V₂ をそのまま取り、W=V₁⊕V₂⊕D₀ と共通射影 π。後続の全水平行 Mi には π|range(Mi) 全射、第三行 U₃ は V₁・V₂ の各々と交わらない。後者から F₃|ker P₀ の各 V_j 射影単射（他ブロックだけなら U₃∩V_{other}）。同一P₀を維持して `higher_private_core_fixed_projection1104`、`higher_actual_initial_core_labels1226`、`higher_actual_same_p_block_readback1248` を消費。各Mi の基底変換を**この証人で定数として固定**し、以後の引き戻しで水平ブロックだけに作用。スカラー方向・shared crossesは固定。一般にゲージを多項式的に選べるという仮定は不要。
3. 元の平面 V₁,V₂ と F₃ を固定するアンカーに対し、初期標的でのゲージ付き行と同じスカラー評価を入れると Q' が非零。よってこの具体的置換で得る polynomial が非零。既合格 `higher_actual_anchored_fibre1159` が同じ初期値で全実差分の単純スペクトルと非零スカラー特殊化を供給し、`higher_actual_owner_iteration1312` が実2辺を全所有者について消費する。
4. スカラー基底は横ブロック数 p₀=2k−3、scalarマークの対角 (m y,y) を固定。スカラー評価の証人 Qmap は対象記録の非対角セル値をチャートに戻し、対角を文字通り0にする。よって `higher_t0_obstruction_hit` の hmark（固定対角基底の消滅）と hp（この Qmap での非零）が、別の抽象スカラー点でなく3で得た**同じコア**の非零スカラー特殊化になる。選ぶ槽は各スカラー基底 j につき同じ spare row 内の三つ。各 spare row の普通 k 本と追加基底の合計 ≤T、および 3T≤B を使い、グループの (j,Fin 3)→Fin B を具体的に単射化する。スカラー基底の純積表示だけではこの槽単射は得られない。元の割当 `higherExtraRowSlot` の第二成分を保持して読戻す。全負荷が同じ核を満たして初めて `higher_t0_same_quotient_kernel_basis` へ進める。
5. 保持水平行・選択マーク・共有セル・全純積基底を元の有限ラベルに読み戻し、`higher_retained_normal_same_raw_reference1139` et seq. から genuine pair-raw Q 点を得る。pairランク同一性（radial span次元 r、各選択像が L）はこの点と一般上界で組にし、`actual_schubert_guard_of_physical_raw_reference` に同じ raw constraint の hRank/hB/hT/hQ を渡す。具体的な一つの retained-to-raw 置換が未実装なので、現在この結論は未合格。

## 真正最大点は既合格の共通 driver を再利用できる

`SharedSpineCase3aLiteralWitnesses.actual_case3a_literal_witnesses` は c<r、固定 xyz ring Z=Z₂⊕(Fin r×Fin c)、rank μ の P(v) kernel chart と base guard、conormal rank p の Nmax guard を受ける。HIGHER に許されない hHalf を仮定せず、同じ chart 上の w、keep、outRows、グローバル hMaxW、各 local w witness、各実 outside determinant witness を返す。Case3a 内部の原証明は単に relabel と pivot chart transfer を行うので、この独立した定理を消費し outside を補助コアから再構成しない。c<r は Strict の c<(a−1)(b−1) と r=ceil(abc/(c+L)) から得る。

`actual_case3a_common_radical_guard` は Z₂ に依存する GS と別項、xyz の座標 cover にだけ依存。元 `actual_case3a_fixedP_and_radical_same_point` で HIGHER に流用できない箇所は冒頭 `actual_case3a_fixedP_literal_guard ... hHalf`。5の本物の GS を Z₂↪Z で持ち上げ、正規点・共通根基・全 local/outside minor の非零積を Z⊕freeNormal でとる。そこで hV/hRad/hE/hν/hσ 等を読む。GS の元の pair 証人で最大余法線まで実現したと見なさない。この段階で初めて static Schubert→真正接触→`actual_case3a_formula4_at_native_point`→平方根矛盾へ進める。無条件 GridSpan・公式除外はない。
