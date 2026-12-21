# HIGHER / FIVECORE continuation (1159)

対象は平方根・無割引枝のみ。新規無条件GridSpan、公式除外、公式提出なし。既合格の算術、旧全域計算、既合格モジュールを再検証していない。

## 受理

- `HigherRetainedSchubertReach1139.lean` / `RectangularH3.LowDeficit.higher_retained_schubert_reach1139`。任意の非零 normal-frame テストの非零 pullback を、共有セルを二重化しない同一の抽象保持レコード上で供給。strict 2.484秒 / 2,429,076 KiB、独立 3.177秒 / 2,102,364 KiB。R2。
- `HigherRetainedPrivateGauge1159.lean` / `RectangularH3.LowDeficit.higher_retained_private_gauge1159`。同じ像を持つ単射私有行写像を移す許容ゲージを構成。shared crossを含むスカラー側全体を点ごとに固定し、全保持像を変えない。strict 2.563秒 / 2,424,412 KiB、独立 3.132秒 / 2,105,332 KiB。R1。
- `HigherT0CoreScalarFibre1159.lean` / `RectangularH3.LowDeficit.higher_t0_core_scalar_fibre1159`。元のブロック差分表の全辺の単純スペクトルを満たすコアで、同じ非零の共同テストをスカラー変数に特殊化しても零多項式にならない。辺別のスペクトル証人を新たに仮定せず、元行ラベルの端点非一致から既合格の actual affine-spectrum open を実消費。strict 2.402秒 / 2,502,532 KiB、独立 3.357秒 / 2,177,480 KiB。R2。
- `HigherActualAnchoredFibre1159.lean` / `RectangularH3.LowDeficit.higher_actual_anchored_fibre1159`。既に同じ初期行を固定して証人で非零な共同テストに対し、初期行の値を変えず全ブロック差分の単純スペクトルとスカラー特殊化の非零性を同時に維持。コアごとのアンカーを引くため差分が文字通り保存される。strict 2.421秒 / 2,508,548 KiB、独立 3.159秒 / 2,177,484 KiB。R1。
- 上記はすべて Strict `-j1 -M3350 -DwarningAsError=true` および独立 `leanchecker -v`、`propext, Classical.choice, Quot.sound` のみ。旧失敗ログは受理記録と分離。

## 残る本体

`higher_retained_schubert_reach1139` の非零性は抽象保持配列上。これを実ラベルの純積配置の非零性と混同しない。原 HIGHER.md §3 の実構成（blob `9890c05652b4bcc9e78cf9b9b0622d22a3c0901d`）で対象の joint polynomial を実コア・スカラー変数へ引き戻し、非零性を証明する必要がある。

1. 最初の二私有 B-plane の直和と残余 D₀ を実コアで取り、第三行・後続私有行の同一射影 P₀ 条件を供給。許容ゲージは各保持域・スカラー交差セルを維持する。原差分表に実ラベルの順序、初回核と全後続因子、スロット予算を与える。単純スペクトルは同一 core fibre で選べる。
2. 共同テストを選んだコアの同じスカラー多項式に落とし、`higher_t0_obstruction_hit` の hmark/hp と `higher_t0_same_quotient_kernel_basis` の三スロットを同じ配置で供給。保持配列の値は実商に読み戻し、別々の共有セルの選択をしない。
3. 実全ラベルの pure kernel から `higher_retained_normal_same_raw_reference1139` を消費。その reference と最大 normal chart・radial/outside pivots を同じ raw 点の非空開で交差させ、静的 Schubert と実Formula 4を既合格算術へ渡す。可動Z/HFの再導入なし。

## 未受理・再開位置

`Pending/Higher/HigherActualPureCoreAppend1159.lean` は同じ実差分の固有基底を使い、古い行ラベルを保存しながら新行を純積基底に足す候補。R2 の証明本体の公理一覧は標準3つだが、Strictは未使用simp引数1件がwarningAsErrorで exit 1（3.288秒、2,773,504 KiB）。独立検証は未実施。Pending版で当該引数のみ除去した。G29専用キューを確保するため今回は再試行せず、次回 `replay-core.sh HigherActualPureCoreAppend1159 R3` から再開。R2入力と失敗ログはDiagnosticにあり、新規証明の合格には数えない。
