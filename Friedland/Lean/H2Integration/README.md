# Friedland H2 の Lean 統合原稿

2026年12月14日の作業ブランチ。検証に使う版は Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。公式の親命題を [UpBoth.lean](current/UpBoth.lean) に転記した。どちらも有限格子上で因子を固定してから任意の複素テンソルを量化する。

## 現在の検証状況を確認する場所

長方形と正方形の親命題は別々の提出対象。以下の記録では研究用の型検査、独立したカーネル検査、公式の受理判定を区別する。下部の各段階に書かれた未解決事項や件数は、それぞれの中間定理を作成した時点の記録である。

| 対象 | 研究用の結論と検証記録 | 公式検査 |
|---|---|---|
| 長方形 H2 | [追加仮定なしの rectangular_h2](integration/RectangularH2.lean) を[転記した公式定義](current/UpBoth.lean)について証明した。[全67モジュールと64件の公理ログ](records/integration/rectangular_closure.txt)を照合済み。 | [分割案](rectangular/README.md) は8分割と18証明。静的検査は通過。[公式実行](rectangular/root_fault.json)では共通祖先の構築で停止。 |
| 正方形 H2 | [square_from_compact](integration/SeedAssembly.lean) は全61組の証明が必要。[直接検証した組](records/integration/square_groups/case_receipts.json)、[数値検査](records/integration/square_groups/combined.json)、[共通の依存](records/integration/panel_dependencies.json)を別に集計する。 | [一次分割](partial/README.md) と第1子だけ静的検査済み。親全体は未完成。 |

[正方形の手順](finite/ASSEMBLY.md) と [証明書の内訳](records/integration/square_groups/README.md) に、原稿の再生成方法、証明済みの範囲、別の検証用環境を使った試験の区別を記載した。

## 各 H2 を独立に判定するための記録

- [共有極の極限行列までの検査](records/integration/limit_dependencies.json) は 64 本の Lean ビルドと独立再検査、61 件の公理ログを照合済み。
- [MarkBridge.lean](integration/MarkBridge.lean) は、もとの接空間の部分行列とラベルごとのブロック対角行列が一致することを、成分とラベルの一致から導く。ランダム列には `Jump.draw_eq` を使用した。
- 正方形の [(13,27) の数値検証](records/integration/numeric13_27.json) には 16 行ずつの検査を合成した境界・最終行列の結果を収録した。[核の検査記録](records/integration/scatter61.json) では、[scatter_rows.py](finite/scatter_rows.py) により 61 組の既存の核の基底を復元しハッシュを照合した上で、自由列の成分と消去の積が Lean の独立再検査を通った分を記録する。
- [作業中の原稿](development/) は検証済み件数から除外する。


- 長方形の [SharedComplete の依存検査](records/integration/shared_dependencies.json) は 62 ファイルすべてで Lean と leanchecker が成功。公理ログ 59 件とオブジェクトのハッシュも照合した。この数は条件付きの帰着までを表す。[BasisLimit.lean](integration/BasisLimit.lean) は低群の標識節点以外を 0 に近づける際の基底係数の連続性と極限値を証明する。
- 正方形の [SeedConnection.lean](integration/SeedConnection.lean) の `bound61` と `exact_draw` は元の乱数列の使用範囲について 20 段の計算で足りることを保証する。[marked61.json](records/integration/marked61.json) には各対角ブロックの各値をラベルと添字から計算し、逆行列検査の入力と一致した記録を収める。再集計は `python3 -B finite/align_record.py WORK --partial --report records/integration/marked61.json` で、ソースだけでなく親のオブジェクトと成功記録を照合する。境界部分、最終行列、組ごとの検査への接続が別に必要である。
- 両親定理は別の提出単位で、いずれも現時点では公式 checker の成功記録を持たない。

## 正方形の核とシュール補行列

[RectSound.lean](integration/RectSound.lean) の `rectangular_product` は、任意の行数と列数について、内側の次元が 262144 以下であれば `productCheck` の成功から 1009 を法とする行列積を導く。[KernelScatter.lean](integration/KernelScatter.lean) の `scatter_zero` はこれを使い、自由座標に置いた 1 とピボットの補正成分との和が選択した方程式を満たすことを示す。これらの [依存検査](records/integration/scatter_dependencies.json) は 11 本が独立再検査を通過。ブロック全体の階数および最終行列への結合は別に必要である。

## 正方形の数値検査の続き

[schur_rows.py](finite/schur_rows.py) は既存の157組のテンプレートについて、各境界のピボット行列 A、残りの境界 B、中央のピボット行 X と残り Y を使う。H = B A⁻¹、S = Y − H X とし、既存の逆行列と S のハッシュを照合する。各テンプレートに H A = B と H X = Y − S の二つが必要になる。

- [314積の再構成](records/integration/schur314.json) は `OPENBLAS_NUM_THREADS=1 python3 -B finite/schur_rows.py WORK all --audit-only` で再現する。これは Python での検査である。
- [RectRows.lean](integration/RectRows.lean) の `productCheck` は非正方行列の積に対して、目標の符号を反転した配列を入力し、1行分の全列を整数の等式で検査する。Lean 入力は `python3 -B finite/schur_rows.py WORK 8_33` のように生成する。[個別検証記録](records/integration/schur_lean.json) には独立再検査まで成功した積だけを計上した。元の添字に関する等式は別に証明する必要がある。


[compact_units.py](finite/compact_units.py) は既存の逆行列を10ビットで格納し、Lean 内で39ビット間隔に展開する。展開後の値そのものを `check` で検査するため、Python の展開規則を信頼する必要はない。[13,23の検査](records/integration/numeric13_23.json) で312次境界と241次の制限行列を各1個確認した。全体の12,389列に対する逐次消去は行わない。ファイルはそれぞれ455,908バイトと310,581バイト。両方を連結した場合に標準上限を満たすとの主張はしていない。

[Window.lean](integration/Window.lean) の `join` は隣接区間を合成し、`cover` が0行目から末尾までの全区間を元の検査に戻す。区間ごとの証明は [windows.py](finite/windows.py) で生成する。

## 正の共通商での共有極

[PoleLimit.lean](integration/PoleLimit.lean) は、左の長い群の数 A が短い群の数 G 以下で右の長い群が少ない場合に、極も極の三乗も互いに異なる配置で Cauchy 型の極限行列の階数が min(AD,GB) 以上であることを示す。さらに極数 w について wA ≤ (d+1)(A+G) を満たす。この極限行列を固定された共有ラベルで実現する段階は別に必要である。


[SharedComplete.lean](integration/SharedComplete.lean) は紙面証明 [共有極の第2〜3節](../../Workstreams/RECT-SHARED/2026-12-12/shared-pole-structured-repair-narrow-strip/PROOF.md) の一極の場合と二つの Fourier 階数計算を含む。`rect_from_opposite` は公式親命題を結論とし、`Opposite` が**未証明の仮定**として残る。

- `prescribed_pole` と `shared_left` は共有ラベルでの重みの自由度を保ったまま、一つの極で左行列を指定できることを示す。
- `singleton_rank` が与える階数の下限は min(A,G) min(D,B)。これに共有ラベル数 p を足して AD 以上なら `singleton_chart` で完結する。
- 残る領域は A < G かつ B < D かつ AB+p < AD と、G < A かつ D < B かつ GD+p < AD。いずれも共通商 d は正、3A < 4G、AD ≤ GB+p である。
- `low_series_rank` と `high_series_rank` は両方向で抽象行列の階数 min(AD,GB) を与える。[SharedCauchy.lean](integration/SharedCauchy.lean) は前者の多項式を共通分母の有理式に戻す。これらを実際の評価行列に、複数の極を共有したまま同時に実現するのが残る課題である。

## 長方形の追加ラベルと正の共通商

[FactorProjection](integration/FactorProjection.lean) は実際の射影を行列積 LZR に分解する。[ExtraInterpolation](integration/ExtraInterpolation.lean) は [追加ラベルの原稿第2節](../../Workstreams/RECT-SHARED/2026-12-12/extra-label-polynomial-cauchy-and-general-dense-allocation/PROOF.md) の左側の構成を任意の共通商 d に対して与える。

- `donor_nonzero` は最後のノードを除いた Vandermonde 行列を使い、逆行列の指定成分が非零であることを証明する。
- `prescribed_terminal` は短い出力路の係数を指定しても、既存の積み重ね行列の階数が保たれる開集合を作る。長い側の終端だけを動かすため、基本のモーメント条件は保存される。
- `extra_left` は共有ラベルの位置に右のノードを置き、非共有の A 個の位置に極を割り当てる。共有ラベルの重みを固定しないため、共有対角条件に接続できる。必要な個数条件は A ≤ q−p。
- `extra_rank` は 4G ≤ 3A かつ D < B のとき、次数 3d+4 で既存の二重 Fourier 構成が使えることを示す。`right_remainder` は実際の右行列から補間多項式を引いた式を導く。
- `column_chart` は非零の入力係数を吸収して元の射影の階数に戻す。`extra_of_right` には右側の実現 `OnRight` が必要。以下でこの実現を証明した。

### 追加ラベル側の完結

[ExtraComplete.lean](integration/ExtraComplete.lean) の `extra_done : Extra` に追加仮定はない。長方形の公式親命題は `rect_from_shared_only` で `Shared` 一つに帰着する。正の商で 3A < 4G の共有極を要する部分はこの定理だけでは解決しない。

1. 三角形の重みを実際の評価行列に入れ、逆行列の短い行が変わらないことから `realize_right` を得る。
2. モニック多項式を複素数上で一次因子に分解し、先に得た Fourier 階数のための分母を長い側の節点から与える。ここでは重根を許す。
3. 短い側を固定して、極と長い側の節点を同じ変数で動かす。階数の下限は非零小行列式で保たれ、有限個の例外を避けることで元の節点条件を満たす。
4. `extra_of_right` に戻して非共有ラベルの構成を閉じ、`lower_by_extra extra_done` と `positive_by_charts extra_done` に接続する。

再現用の入口は `python3 -B verify.py extraComplete --kernel`。[検証区分](records/integration/extra_dependencies.json) はソースと生成物のハッシュを照合した時点の記録。未再検査のファイルは build_only に残す。

## 正方形61組の数値証明と適用範囲

[NumericRows.lean](integration/NumericRows.lean) の `check` は左辺を10ビット、右辺を39ビットで格納し、出力行ごとに一度だけ合同式を検査する。[NumericSound.lean](integration/NumericSound.lean) の `certified` により、検査成功なら入力から復号した行列に右逆がある。任意の入力配列に対する証明であり、配列の正しさを公理にしていない。

- [ハッシュ記録](records/integration/numeric61.json) の対象は61組の対角ブロック851個、(8,33) の境界2個と最後の核への制限1個。19ファイルに分け、854個の `check = true` を `decide +kernel` で証明し、各宣言の公理と各ファイルの `leanchecker` 終了を確認した。
- 数値配列の復元には元のテンプレート、保存されたピボットと逆行列のハッシュを使う。生成した配列と `coreMatrix` などの定義との一致、残りの境界・最終行列、Schur 等式、核基底等式の個別証明が必要。854件は親定理を閉じた件数ではない。
- [TemplateRestriction.lean](integration/TemplateRestriction.lean) の `via_templates` は各核基底の列が一つの群にだけ台を持つとき、同一テンプレートの制限が共有できることを示す。[JumpKernel.lean](integration/JumpKernel.lean) は合同法の任意の初期値に対して20段の二進合成が元の漸化式の指定位置に一致することを示す。これらの証明に有限体の外部検算を用いていない。

Lean 4.33.1 を選択し、このディレクトリから以下で数値部分を再生成できる。初回は空の作業先を使い、再開時は同じ作業先を指定する。入力、環境、ソースと生成物のハッシュを比較して成功分を再利用する。

```sh
python3 -B finite/replay_rows.py /tmp/friedland-sq-products --report /tmp/friedland-sq-products.json
```

## 正方形の積から親命題への接続

[SparseCore.lean](integration/SparseCore.lean) は `square_from_packed` で正方形だけを結論にしている。残る仮定は `∀ i : Fin 61, packedCheck i`。この仮定は圧縮した証明書の行列等式・台・分割を含み、外部の検算結果から自動的に真になるものではない。

1. 各境界ブロックに対する右逆行列の検査と、2個の積 H Bₚ = Bⱼ、H Wₚ = Wⱼ − S により Schur 行 S を同定する。検査時に逆行列の定義を展開する必要はない。
2. 共通行の対角ブロックに対する右逆、選択した共通行と核基底との零積、制限後の正方行列に対する右逆を検査する。
3. `blocks_valid` と `packed_seed` で既存の `CoreTest` と `Smaller` に戻し、既存の有限幅被覆に接続する。

[restrict61.py](finite/restrict61.py) は保存済みの各核基底の各列が一つの群にだけ台を持つことを確認し、同じ型の制限を一度だけ計算する。61組の [照合結果](records/integration/restrict61.json) で制限の積は1,300個から157個になる。ここで確認したのは有限体での外部計算であり、Lean における各組の証明は残る。

## 依存29件の追加検査

[実行記録](records/integration/closure-partial.txt) の末尾にある29件は Lean.Environment.replay の一括実行で、終了コード0。4,823宣言のうち [13件](records/integration/replay_exceptions.txt) は Lean が再帰関数用に生成した partial 宣言で、再検査の対象外。型の一致を確認した最終証明や公式チェッカーの合格とは別に扱う。[再現用スクリプト](records/integration/batch.py) は既存のソースとオブジェクトのハッシュを確認し、[一括検査](records/integration/ReplayBatch.lean) と [除外宣言の列挙](records/integration/Skipped.lean) を実行する。

## 正方形の疎行列検査

[SparseProduct.lean](integration/SparseProduct.lean) の `sound_rows` は、長方行列の積を1行ごとの整数等式で検査する。各行の台の外がゼロであることを要求し、出力の各成分を39ビットずつに分ける。1行の台が262,144個以下なら、各桁の上界は 1008 + 262144 × 1008 × 1023 < 2^39。桁上がりを防いだうえで、1009の倍数判定が各成分に及ぶことを示す。Lean と leanchecker の両方で検査済み。

[再現コード](finite/sparse61.py) では保存した選択行、核の基底、局所逆行列、Schur 行、最終小行列と逆行列をハッシュで照合し、同じ整数等式を外部で検算した。[61組の記録](records/integration/packed61.json) には1,444個の積、106,260行がある。左辺係数の総数50,348,515のうち、実際に右の行と掛ける非零係数は20,069,156個。(13,23) は18個の積と779行。これは列ごとの Lean 定理の数を表すものではない。61組の個別の Lean 証明は未完了。

新しい出力先で `OPENBLAS_NUM_THREADS=1 python3 -B finite/sparse61.py OUTPUT.json` を実行し、上記の記録と比較できる。既存の出力先を指定すると入力ハッシュ一致時に既存行を再利用するため、独立再計算には新しい名前を使う。

## 長方形の両側の極

[MomentShift.lean](integration/MomentShift.lean) と [PoleRows.lean](integration/PoleRows.lean) は、実際の正規化評価行列で長い入力路から短い出力路への成分に限り、位置が1つ進むたびに極の3乗が掛かることを示す。条件は各ノードで k(x)(x−λ) が同じ定数であること。定数1は通常の極、0は追加ラベルにだけ台を持つ留数を含む。[AntiForm.lean](integration/AntiForm.lean) は反対角への埋込みと符号つき射影を成分の和に展開する。

## 依存検査の読み方

[長方形の記録](records/integration/rect_dependencies.json) と [正方形の記録](records/integration/square_dependencies.json) は別々に作成した。対象はそれぞれ `FullRoute`、`CoreSplit` の研究用モジュールで、いずれも条件付きの帰着である。前者はプロジェクト内の依存55件すべてが Lean と leanchecker に成功し、公理を出力する52件のログを監査した。後者の記録は未完了で、`build_only` に独立検査のないモジュールを列挙した。`environment_replay_only` は Lean.Environment.replay の成功記録とソース、オブジェクトの双方のハッシュが合う項目。これを leanchecker の成功件数に加えていない。Mathlib、Lean、上流チェッカーはこの依存件数には含めない。

`python3 -B records/integration/coverage.py BUILD FullRoute --objects` でソースとオブジェクトを照合できる。正方形では対象を `CoreSplit` にする。未完了の場合は終了コード1を返す。`--objects` を外すとソースだけを照合する。新規生成時に `--sparse-grid` と `--sparse-grid --pure-heads` の両設定を試し、両入口の依存ソースのハッシュが一致することを確認した。旧集成版の依存数は設定によって異なる。

## 長方形H2の二分と正の共通商

[FullRoute.lean](integration/FullRoute.lean) の `rect_from_charts` は長方形H2の公式命題を結論とする**条件付き**定理。参照した [共有極の原稿](../../Workstreams/RECT-SHARED/2026-12-12/shared-pole-structured-repair-narrow-strip/PROOF.md) の第5節に従い、未解決の領域を二つの局所構成に絞った。

- `Extra` では 4G ≤ 3A のとき第三軸を二分する。[SplitGates.lean](integration/SplitGates.lean) で二つの商の比較を個別に証明し、各ブロックで q−p ≥ A が成り立つようにした。商ゼロで残っていた領域は `lower_by_extra` で全てこちらに帰着する。
- `Shared` では共通商 d が正、3A < 4G で p=q のときの実現と階数が残る。`positive_by_charts` は正の商の公式子命題を二つの構成から導く。
- [PartialChart.lean](integration/PartialChart.lean) は共有ラベルが一部の場合も元の接空間に戻す。[BlockGate.lean](integration/BlockGate.lean) はゼロ剰余、AD ≤ p、商の不一致、既存の整列済み単一積の各場合を処理する。`Need` が要求する `Chart` は左側実現と右側階数条件を含む。目標は AD−p 以上の階数で、必要な不等式 AD ≤ GB+p を証明済み。
- 検査の入口は `python3 -B verify.py fullRoute --kernel`。この定理だけでは `Extra` と `Shared` の証明は得られない。

## 正方形H2の独立した入口

[Square61.lean](integration/Square61.lean) の `square_from_minors` は正方形H2の公式命題を結論とする**条件付き**定理。61組のシード・寸法の一覧、旧リストの40組と21組への対応、テンプレート数157、総ブロック数1,300をLeanで検査した。`∀ i, required i` は正則性を要求する。入口は `python3 -B verify.py square61 --kernel`。入口単体のカーネル再検査は成功、全依存の再検査は別に追跡する。

[CoreSplit.lean](integration/CoreSplit.lean) はブロック対角行列の正則性、零積、核への制限の正則性から、元の `SeedMinors` に接続する。強い方の入口 `square_from_blocks` には `∀ i, checkCore i` の証明が必要である。検査の入口は `python3 -B verify.py coreSplit --kernel`。

[CoreCompression.lean](integration/CoreCompression.lean) の `eliminate_core` は、共通方程式で先に消去し、核に制限した行列の全射性から元の小行列の全射性を導く。[再現用スクリプト](finite/compress_core.py) は `OPENBLAS_NUM_THREADS=1 python3 -B finite/compress_core.py OUT.json` で [保存した証明書](finite/core61.json) を生成する。局所の境界と消去結果は既存の検査値と照合し、共通方程式については小ブロック851個（最大37次）と核上の行列61個（最大1,250次）を外部検査した。共通部分の正則性を調べる正方行列の要素数は計31,546,791から14,903,473となる。この数には基底の計算や積の検査は含めない。例えば (13,23) では共通部分が325次から241次になる。外部検査はこの入力がLeanでの証明に適するかを確かめる目的である。

## 共通商の残余核と共有ラベル

[QuotientBlocks.lean](integration/QuotientBlocks.lean) は任意の共通商 d に対し、残余核と A 行 D 列の行列空間の線形同型 `coords` を構成した。短い左経路と長い右経路の組から G 行 B 列の交代対角和を取り、元の作用素との合成がゼロになることと全射性を証明した。

[ScreenTests.lean](integration/ScreenTests.lean) は固定した線形射影の後で、右側の正則性と共有対角条件を同時に満たすスカラー検査を選ぶ。[ProjectedOwners.lean](integration/ProjectedOwners.lean) の `owner_lift` が、この検査を元の接空間に持ち上げる。[CommonLift.lean](integration/CommonLift.lean) の `balanced_lift` では、全ラベルを共有する場合の最終結論は公式の `BoundedWitness` となる。仮定 `Repair` は、左側の実現可能性と、右側の一つの正則な特殊化で射影後の階数が AD−p 以上になることを要求する。これらの仮定の充足は別途証明を要する。

## 正方形の有限体検査

[SquarePivot.lean](integration/SquarePivot.lean)、[SquareTemplates.lean](integration/SquareTemplates.lean)、[SeedFamily.lean](integration/SeedFamily.lean) は、シードから因子を作り、対角成分の非零性と同一テンプレートの局所行列の一致を証明する。`bounded_seed` に残る `SeedMinors` は有限体上の二種類の正則性である。行選択を固定した後、[独立の逆行列検査](finite/verify_templates.py) により、局所157個と共通61個で左右両方の積が単位行列になること、および行消去後の行列ハッシュの一致を確認した。実行は `OPENBLAS_NUM_THREADS=1 python3 -B finite/verify_templates.py OUT.json`。結果は [検査値](records/integration/inverses61.json) と照合できる。この外部計算は Lean の正則性証明には数えない。

## 正方形H2の行選択とブロック消去

[未完了の61組](finite/pending61.csv) と [既存の対角型証明のシード](finite/inputs.json) を照合し、[61組分の行番号](finite/templates61.json) を保存した。GF(1009) で1,300ブロックを157個のテンプレートに分け、境界小行列157個と共通部分の小行列61個で必要なピボットを確認した。元の証明書の係数と選択行は SHA-256 で照合できる。この計算は外部の有限体計算であり、個別の正則性はまだ Lean の結論に含まれない。

- シードから再計算するには `OPENBLAS_NUM_THREADS=1 python3 -B finite/template_pivots.py build DIR`。記録から復元するには `python3 -B finite/template_pivots.py restore DIR`。両方で同じ JSON 61件を得た。
- [旧版の専用因子を使う22組](finite/head_schur.json) では、元の専用因子から548個の局所ブロックと22個の共通小行列の行を選んだ。22組は上の61組に含まれる。再計算には `OPENBLAS_NUM_THREADS=1 python3 -B finite/head_schur.py BUILD DIR`、復元には `python3 -B finite/schur_archive.py BUILD DIR` を使う。BUILD は verify.py plan で生成したソースの場所。
- [HeadSchur](integration/HeadSchur.lean) と [HeadSchurUniform](integration/HeadSchurUniform.lean) は任意の行選択に対して、境界ブロックと Schur 補行列を使う十分条件を証明する。(13,23) の元の h=7 の証明では重複する接空間方程式を取り除き、残余行数を各ブロック55から29へ減らした。正則性の判定に必要な行列は416次が8個と637次が1個。交差部分は既存の Lean 定理を使用。別の対角型 h=5 では312次が1個と325次が1個になる。
- ファイル中の p は境界用の行、j は残余用の行、e は共通部分の行で、添字は0始まり。e は最初に全共通行、次に各ブロックの残余行を番号順に並べた行列に対するもの。行選択に使った C++ の結果を Lean に公理として与えることはしない。

## 長方形H2の独立した入口

[StripComplete.lean](integration/StripComplete.lean) の `liftRemaining` は [原稿](../../Workstreams/RECT-SHARED/2026-12-12/unbalanced-chain-complete-h2-paper/PROOF.md) 第5節の持ち上げを証明した。第6節の `strip_all` は 5≤b<c<2(b−1)、r=⌈3bc/(b+c+1)⌉、26b<15r、4r<7b の全域で、複素テンソルに先立って固定した有限格子上の因子を与える。個別の数値検査は使わない。

1. [DonorLift](integration/DonorLift.lean) は通常の極と追加ラベルの留数を同じ差商公式で扱う。一致点では共有対角条件を使う。
2. [PinnedOpen](integration/PinnedOpen.lean)、[DonorSample](integration/DonorSample.lean)、[ReadDonors](integration/ReadDonors.lean) は追加ラベルの行を固定したまま、全高群の指定列を読み出す。他の列への寄与がゼロであることも示す。
3. [RealizeDonors](integration/RealizeDonors.lean) は対角条件を満たす右側ノードに合わせて左を再構成する。[MixedChord](integration/MixedChord.lean) と [SharedLabels](integration/SharedLabels.lean) で階数と対角条件を同時に保ち、[MixedWitness](integration/MixedWitness.lean) で核の次元上界を導いて元の局所接空間に戻す。
4. [公理出力](records/integration/StripComplete.txt) の4定理の依存公理は propext、Classical.choice、Quot.sound のみ。検証対象のプロジェクト内47モジュールはすべて Lean と leanchecker を通過した。ソースと olean の SHA-256、44個の公理ログを照合した。外部 Mathlib 全体と上流公式チェッカーはこの件数に含めない。

再構成の入口は `python3 -B verify.py stripComplete --kernel`。保存した検査記録とファイルを照合するには `python3 -B records/integration/closure.py BUILD StripComplete --objects` を使用する。BUILD は生成した Lean ソースと同じ版の olean を含むディレクトリ。ソースだけなら末尾のオプションを外す。

`rect_after_strip` は公式長方形H2と未証明の二領域の同値を示す。残りは商ゼロで 15r≤26b の LowerStrip と、同じ長方形H2の下位にある正の共通商の枝。以下の過去の条件付き帰着は経過記録である。正方形H2は別に提出する。

## 12月14日の検証状況（以前の帰着）

[長方形の核の次元を使う証明](integration/JointBudget.lean) が、両親命題の現在の入口。再検査は `OPENBLAS_NUM_THREADS=1 python3 -B verify.py jointbudget --kernel`。

第一段階の商がともにゼロで 5b<3r、4r<7b、3r<4c、5c<4r、12b≤7r とする。A=2b−r、G=3r−5b、B=r−c、D=4c−3r と置く。k=A−G、j=B−D、x=G mod k、z=D mod j である。

- G/k と D/j の整数商が異なる場合、一方の経路の長さは全て他方以下になる。核がゼロか、余核がゼロで核の次元が AD−GB≤r となる。
- 整数商が等しい場合、核の次元は (k−x)z に等しい。これが r 以下なら、どちらの整数商も扱える。
- 2極だけを残した経路の行列に対して perturb_shift と spectral_rank を使い、階数を下げずに scaled_slots の形に移す。12b≤7r は A≤2G を保証する。ここから既存の JointWitness.of_slot_data と有限格子への補題で元の BoundedWitness に達する。この枝で LiftRemaining は使わない。
- [独立の整数テスト](test_budget.py) は 5≤b≤1200、b+1<c<2(b−1) の全範囲で OutsideSplit の対象を数える。101,211組のうち28,280組が新しい十分条件に入る。内訳は商が異なる10,914組、等しい17,366組。残りは72,931組。この個数は Lean の実行回数や、元の問題全体の進捗率を表さない。

snapshotBudget は正方形の small40 と highTarget、長方形の BeyondBudget と H2 の下位の正の商の枝に帰着する**無条件の同値定理**。overflow は 12b≤7r の範囲で BeyondBudget に残るためには二次の商が等しく、二つの余りがともに正で、積が r を超える必要があることを示す。example53、example64、example113 はそれぞれ (b,c,r)=(53,72,91),(64,86,110),(113,155,196) について BoundedWitness を無条件に示した。

[両方の親命題を一緒に読む入口](integration/JointPaths.lean) を `OPENBLAS_NUM_THREADS=1 python3 -B verify.py jointpaths --kernel` で検査できる。正方形と長方形で共通の定義を一度だけ読み込む。Lean の厳格なコンパイル、最終モジュールの leanchecker と [88件の公理出力](records/integration/JointPaths.txt) を確認した。ファイル自体は153,404バイト。依存を含めると112モジュール、33,051,732バイトで、公開提出用の独立ファイルにはなっていない。

- snapshot61 は無条件の同値定理である。両親命題を証明するには右辺の各項の証明が要る。
- after_lift は第6節に対応する追加の同値定理で、LiftRemaining が前提。これを満たせば長方形の商ゼロの残りを 15r≤26b まで絞れる。長方形H2の下位分割にある正の商の H3 は引き続き必要である。

[全ての経路寸法に対する構成](integration/AllPathSizes.lean) の all_dimensions は次の仮定で AtSize A G B D を証明する。

- G<A、D<B、3(A−G)≤G、5A+2G≥4B+D+(A−G)。
- 商や余りの比率の条件は不要。第2節の4個のクロネッカー積について、座標の埋め込み、フーリエ構成、次元変換の三つを使った。castling は大きい側の核の次元が小さい側の核の次元以下であることを示す。原稿の等式のうち、最大階数に必要な向きを使っている。
- free_table は4項を二次修正の反対角和に埋め込む。t=3 も含む。第4節の HIGH と LOW の外側を balanced_four で覆い、残りに skew_at を使う。
- unbalanced_local は原稿第6節の局所条件からこの定理を適用する。examples_second は (b,c)=(19,27),(121,167),(91,126),(214,294),(243,335) の第2ブロックで検査した。順に商の不一致、余りゼロ、平衡、LOW、HIGH である。
- strip_of_lift は **LiftRemaining を仮定する**。共有ラベルの対角条件を満たし、実際の接空間への持ち上げを示すと、26b<15r かつ 4r<7b の範囲で BoundedWitness が従う。AtSize はこの持ち上げを含まない。再検査は `python3 -B verify.py allsizes --kernel`。

[寸法からの適用](integration/ChartDimensions.lean) の chart_dimensions は、a=A−G>0、c₀=B−D>0、3a≤G、5A+2G≥4B+D+a が前提。G を a で、D を c₀ で割り、余りを x,z、補数を y=a−x,w=c₀−z とする。商が異なるか一方の余りが 0 なら、全ての経路の長さが一方向に比較できる。商が同じで両方の余りが正なら、11y<3x かつ 11w<3z、または 11x<3y かつ 11z<3w の場合を扱った。結論 AtSize は四つの次元の一致と全ラベルでの ChartWitness の存在である。再検査は `python3 -B verify.py dimensions --kernel`。

[長方形の非平衡な経路の構成](integration/FullPathChart.lean) では[原稿](../../Workstreams/RECT-SHARED/2026-12-12/unbalanced-chain-complete-h2-paper/PROOF.md) 第4節の HIGH と LOW から、第5節の全ての共有ラベルを含む実現までを1つのファイルにまとめた。Lean と leanchecker で検査し、[22宣言の公理](records/integration/FullPathChart.txt) を記録した。入力は h,k,n,w,e,t で、e≤1、k,w>0、11k<3(2h+e)、11w<3n、t≥3 を仮定する。場所を指定する数値条件は原稿の q−p≥A−G に対応する。再現には `python3 -B verify.py fullchart --kernel` を使う。

- columns_le は物理的な写像の各基底ベクトルの像を読むことで階数の下界を与える。table_upper は全経路に対する逆向きの上界である。high_of_physical と low_of_physical で既存の physical_rank に接続し、unbalanced_tables は経路の表の最大階数を導く。端の次数が関わる t=3,4 を含む。
- high_all と low_all は節点が重複しないこと、左右の共有ラベルの一致、補間可能性、selectedSum の最大階数を同時に満たす。ChartWitness.reader はその左側の補間を実際の行列 F として選び、Fixed F と最大階数を保つ。
- [添字の独立テスト](test_path_shapes.py) は両方の向きで核と余核の基底の添字を列挙し、集合の一致と重複の有無を検査する。実行は `python3 -B test_path_shapes.py`。検査した576組は一般定理の回帰テストである。

この段階での行列は原稿の修正項の行列である。共有ラベルに対する対角条件を合わせて、全体の接空間が張られることと、公式の有限格子上の結論を示す部分が残る。下記の各段階の仮定のうち、非平衡な2分岐での表の階数と補間は上のファイルで解決した。

Lean と leanchecker の両方で検査した [Joint61](integration/Joint61.lean) の snapshot61 は正方形の残る40組と21組、長方形の2条件と、両方の親命題の連言が同値であることを示す。[61組の表](finite/pending61.csv) では古い添字も保存した。再現には `OPENBLAS_NUM_THREADS=1 python3 -B verify.py joint61 --kernel` を使う。ここでの61はこの帰着方法の有限リストの長さである。

[共有点がない場合の原稿](https://github.com/miracleyacchi-lab/open-math-research/blob/a58ad75bb113d208c73928825e8cfd351f48c817/Friedland/Workstreams/SQUARE-H2/2026-12-14/negative-defect-heads/PROOF.md) の k=0 の構成を用いた。[PureSlices](integration/PureSlices.lean) は第1軸の係数を標準基底に固定した局所行列をスライスに分ける。各スライスの単射性を同時に満たす係数の存在は、既存の common_injective で得る。交差部分を同時に満たす段階では既存の bounded_of_local を使い、第1軸の係数を再び自由にする。

[PureCoordinates](integration/PureCoordinates.lean) では m=2q+h、必要な点数が qa、2h+2+p≤a、h²≤qp、h>0 の場合を一括して扱った。自分の点の2方向の腕で読む座標以外は、各ブロックで 2h+1 個の評価と、共通部分のための p 個の評価で覆う。これにより (a,m,q,h,p)=(11,36,16,4,1) と (13,55,25,5,1) が従う。各スライスの係数の選択は異なってよいが、全てに共通な係数の存在を上の補題で保証する。

`OPENBLAS_NUM_THREADS=1 python3 -B verify.py plan --sparse-grid --pure-heads` で、以前の66組のうち5組を新しい証明に置き換えた[全体の依存関係](records/integration/pure_plan.txt)を再計算できる。3組だけ差し替えたときの1,307件から、正方形は1,283件になった。引数 plan を combined に変えて --kernel を付けると全体の検査を開始する。この件数は依存するソースを数えたもので、61組の検査は完了していない。

[分割候補の個別検査](partial/evidence/isolated-checks.txt) では、公式の定義を使った2件の分割とそれぞれの第1子が、原文のガード4件を通過した。6モジュールの leanchecker による再検査も成功した。[対象のハッシュ](partial/evidence/isolated-checks.json) と [再現方法](partial/README.md) を参照。祖先の証明を含めた上流の一括検査は未完了である。

[Joint63](integration/Joint63.lean) の snapshot63 は両親命題の連言を、正方形42組と21組、長方形の OutsideSplit と正の商の容量超過の場合に帰着する同値式である。Lean と leanchecker の検査が成功した。[63組の表](finite/pending63.csv) には元の107組および66組での位置も残した。3つの格子で解消したのは (9,217)、(11,441)、(13,781) の3組である。これらは元の添字を0から数えた場合の62、81、95にあたる。再現には `OPENBLAS_NUM_THREADS=1 python3 -B verify.py joint63 --kernel` を使う。検査対象の入口は1つだが、依存する検算データは標準のファイル上限を超える。

[FillLabels](integration/FillLabels.lean) は右の点と左の点が一致することと、両者が指定された同一の共有ラベルに対応することとの同値を示す。[PairLabels](integration/PairLabels.lean) はこれと補間を合わせ、[PairedRepair](integration/PairedRepair.lean) は右の実現と左の補間の節点をそろえた。いずれも Lean と leanchecker で検査した。各追加行列は自分の列だけを使う。まだ左側の射影を実際の因子として実現し、共有ラベルのテストと両立させて、元の接空間の主張に移す必要がある。再現には `python3 -B verify.py paired --kernel` を使う。

[両方の入口](integration/FriedlandH2.lean) は統合途中の原稿である。[長方形の単一ファイル](combined/RectAll.lean) は同じ定理を読むための連結版。検査したモジュールは [検査結果](records/integration/checked.json) の source_sha256 で識別する。leanchecker は個別の再検査を指す。両方の親定理を無条件に検証した状態には達していない。

- 長方形は [2極の構成](integration/TwoPole.lean) と [適用範囲](integration/ReverseRegion.lean) をモジュール単位で検査した。[原稿第6節の分割](integration/PaperSplit.lean) の after_split と [第3～4節の補題の連結版](combined/Secondary.lean) は Lean と leanchecker を通った。OutsideSplit と正の商の容量超過の場合が残る。
- 正方形は [Finite85](integration/Finite85.lean) で残った19組、45組、21組のうち、19組の消去計算と `BoundedSquare` への移行を終えた。[SegmentedFrontier](records/integration/SegmentedFrontier.txt) が残り45組と21組の連言と正方形の公式命題との同値を与える。分割した5つの大きな消去計算も元と同じ係数・順序で検査した。再現には `python3 -B verify.py segmented --kernel` を使う。
- [Joint66](integration/Joint66.lean) は上記の同値と長方形の after_split を合わせた。ここでの H3 は長方形H2をさらに分割した子である。検査結果は [checked.json](records/integration/checked.json) に記録する。再現には `python3 -B verify.py joint66 --kernel` を使う。
- 長方形の原稿第5節について [境界写像の開性](integration/OpenSpectrum.lean) を、行列の微分から得られる成分ごとの一次方程式を解いて示した。[NearSpectrum](integration/NearSpectrum.lean) は対角成分が相異なる非零の対角行列の近傍で、右の補間に必要な対角化と逆変換を得る。両方とも Lean と leanchecker を通った。再現には `python3 -B verify.py near --kernel` を使う。
- [分割候補の原本4件](partial) は固定した公式ツールの静的検査を通った。各第1子に対応する。上流の check-proof で受理された記録ではない。祖先モジュールを含む検査では、親より前の OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2 で終了コード137が記録されている。

[固定した検査コード](https://github.com/lefttosolve2/open-math-agents/blob/4a1e3de93ad59298bf613d82bd2a2cd660dd66c1/tools/lint.py#L857-L872) の標準上限は512 KiB。問題ごとに例外指定があり得る。閲覧用の RectAll は904,019バイトで標準上限を超える。研究版では入口をまとめ、提出候補は個別に検査する。

## 長方形

[ActualPaths](integration/ActualPaths.lean) の path_realization は、原稿第5節の経路長を可変のまま、同一の節点の組に対して左側の補間と右側の実現を同時に与える。block_entry は第3節で使った各 pair の成分を照合する。[MatrixShift](integration/MatrixShift.lean) の shift_selector と matrix_terminal から、右の初期列と1回目のシフトが2つのセレクタに一致し、長さ t+1 の列の先頭に t+2 回のシフトを作用させると自由に指定した終端列を得ることが従う。これらを three_term で合わせた。再現は `python3 -B verify.py actualpaths --kernel` で行う。

[ChosenEndpoints](integration/ChosenEndpoints.lean) は補正を指定した端点の集合 U に制限する。端点ごとに使う補助ラベルは1個であり、残りでは0個である。one_count と end_assignment によって容量と補正行列を同じ U から計算できる。再現には `python3 -B verify.py chosen --kernel` を使う。

[EndpointAction](integration/EndpointAction.lean) の donor_action で、長さ t と t+1 の組から来る核ベクトルにこの補正を作用させると第4節の deltaBlock と符号まで一致することを示した。再現には `python3 -B verify.py endpoints --kernel` を使う。

[BlockKernel](integration/BlockKernel.lean) の to_paired は行列のベクトル化と元の2項作用を結ぶ。既存の grouped_kernel_dimension を使い、全経路で base_nullity が核の次元を、projection_kills が各対角成分で像を消すことを示した。再現には `python3 -B verify.py blocks --kernel` を使う。pathBase + pathExtra の階数を求めるには、全経路での補正の射影と最大階数の定理を結ぶ必要がある。さらに共有ラベルの対角条件を含む元の因子の構成と有限格子上への移行が残る。

[非平衡鎖の原証明](../../Workstreams/RECT-SHARED/2026-12-12/unbalanced-chain-complete-h2-paper/PROOF.md) 第6節は、[狭い帯への帰着](../../Workstreams/RECT-SHARED/2026-12-12/shared-pole-structured-repair-narrow-strip/PROOF.md) と以前の補題を使って全範囲を扱う。原稿の依存関係をたどるには、[RectOpen](base/RectOpen.lean)、[実際の極の行列](base/ActualCauchy.lean)、[左側の補間](base/FreeSlots.lean)、[フーリエによる階数](current/FourierRepair.lean) の順に参照する。旧版での残件との同値は [TwinWidth.exact_iff](base/TwinResult.lean) にある。

## 正方形

[全域の分割](../../Workstreams/SQUARE-H2/2026-12-13/complete-coverage/PROOF.md) から [107組の証人](../../Workstreams/SQUARE-H2/2026-12-13/diagonal-stack/PROOF.md) に進む。旧版 [Fixed74](base/Fixed74.lean) は33組の個別証明を使用する。さらに [8組の個別証明](current/Additional.lean) を加えた。[残件表](finite/pending66.csv) はこの経路でカーネル証明が必要な組。外部計算で全組の階数を確認している。107組は数学上の未解決例のリストではない。[Coverage](current/Coverage.lean) の単独検査は WidthStep を仮定している。

## 検査の範囲

[旧版の測定記録](records/prior/results.json) と [独立環境での検査](records/isolated/status.txt) はそれぞれの原稿に対する過去の記録。base と current は同名の定義を含むため、別々に検査する。これらの部分証明の成功だけで両 H2 の無条件の証明や公式検査の成功は主張しない。finite のスクリプトは NumPy を用いた計算の再現に使う。

## 今回の統合

長方形では $r=\lceil 3bc/(b+c+1)\rceil$ と置く。[RectFrontier.upper](integration/RectFrontier.lean) で $5\le b<c<2(b-1)$ かつ $7b\le 4r$ の全域を証明した。$7(b+1)\le 5c$ は十分条件。結論は $6bc+1$ を大きさとする有限格子での BoundedWitness。

1. [CauchyInterpolation](integration/CauchyInterpolation.lean) で Lagrange 補間を展開し、共通の極の分母を消す。狭い帯への帰着の第3節で、左右の商がともに 0 の場合に当たる。
2. [Separate](integration/Separate.lean) で重なった節点をずらし、ランクを保つ実際の節点を取る。
3. [FullPole](integration/FullPole.lean) でフーリエ行列のランクを SlotData に変換する。$A=2b-r, G=3r-5b, B=r-c, D=4c-3r$ として $A\le G$ かつ $B\le D$ の場合に使う。
4. 既存の JointWitness.of_slot_data と full_owner_witness で元の接空間に戻し、bounded_of_complex を適用する。他の大小関係は従来の1極または商の不一致の証明を使う。

[検査した公理](records/integration/RectFrontier.txt) と [旧版の十分条件との有限比較](records/integration/rect_compare.txt) を分けて保存した。比較対象は [比較コード](finite/rect_compare.py) の old 関数で、格子上の全探索を行った件数ではない。

正方形の [107組の計算記録](records/integration/verify107.txt) は有限体での再計算結果。統合用に [assemble.py](assemble.py) が、107組の配列、旧33組の証明、新8組の証明と幅の拡張を同じ名前空間の定義で扱うファイルを生成する。Accounting.width の引数 OriginalWidth と Known は、それぞれ ClosedAxes.by_width と個別33組の証明が必要。SegmentedFrontier の検証記録でこの接続の成否を確認できる。

## 再現手順

上記の Mathlib をビルド済みの環境で、その依存先を含む LEAN_PATH を設定してこのディレクトリから実行する。固定版を変えたときは別の空ディレクトリを --build で指定する。

```bash
python3 -B verify.py emit
python3 -B verify.py frontier --kernel
python3 -B verify.py rect --kernel
python3 -B verify.py accounts --kernel
python3 -B verify.py square --kernel
```

emit は原稿を .h2-build に生成する。one で長方形の単一ファイル RectAll.lean を試験できる。frontier は上記の無条件の範囲、rect は残る条件との同値、accounts は正方形の添字対応、square は旧版の依存定理を含む統合検査を対象にする。--kernel では末尾に加え内部モジュールも leanchecker で再検査する。単独検査済みの部分も環境変更で再検査が必要になる。ここに記載するのは再現コマンドであり、実行結果は records を参照。

### 長方形で残る命題

[RectExact.original_iff](integration/RectExact.lean) と [公理の出力](records/integration/RectExact.txt) を参照。商 $(2b-r)/(2r-3b)$ と $(r-c)/(3c-2r)$ は自然数の除算である。商がともに 0 の場合は $5b<3r, 4r<7b, 3r<4c, 5c<4r, r<(7b-4r)(4c-3r)$ を満たす非隣接の組に限ってよい。この場合の証明と、商が一致して正かつ容量超過となる場合の証明を合わせることは、元の長方形 H2 と同値である。後者の記号 H3 は [局所的な三分割案](current/BothReductions.lean) での番号であり、a ≥ 4 の別問題を指さない。

## 正方形の旧証明を再利用する経路

66組のすべてに対応する BoundedSquare 定理の原稿が、同じリポジトリの [既存の証明](../../../ResearchVerification/Friedland/SquareH2) にある。[対応表](finite/legacy66.csv) は組、定理、ファイルの SHA-256 を記録している。[legacy.py](legacy.py) は元の1,301モジュール全体のハッシュを照合し、短縮版に既に入っている共通部分への import を付け替える。各証明の本文は元のままである。

[LegacyTable](combined/LegacyTable.lean) で66組の順番を確認し、[Legacy66](combined/Legacy66.lean) で個別定理を参照する。[SegmentedFrontier](combined/SegmentedFrontier.lean) は旧33組と追加8組を幅の拡張に接続し、[SquareAll](combined/SquareAll.lean) は残りの66組を代入する統合原稿である。combined 内は閲覧用の抜粋であり、検査には生成された依存先が必要となる。

```bash
python3 -B verify.py plan
python3 -B verify.py table --kernel
python3 -B verify.py grid --kernel
python3 -B verify.py combined --kernel
```

plan は依存先の存在とサイズを検査する。table は66組の対応、grid は3組の旧グリッド構成、combined は正方形の最終命題を対象にする。[ソース集計](records/integration/sources.json) はこの版での依存関係の集計。正方形の終端までカーネルが通ったという意味ではない。Lean の対象名には元の構成で使った証明済みの名前もあるため、前の版のビルド結果を混ぜずに検査する。


### 2極による逆向きの構成

$A>G>0, B>D>0, A\le 2G$ のとき、[従来の4次式の補間](base/QuarticReal.lean) で右側の各行を2つの極で別々にスケールし、[フーリエによる階数](current/FourierRepair.lean) の次数1の場合に帰着させた。ここでは $A=2b-r, G=3r-5b, B=r-c, D=4c-3r$。

- $DA\le BG$ かつ $A\le G+\gcd(A,G)$、または $BG\le DA$ かつ $B\le D+\gcd(B,D)$ で成立する。
- 例として $(b,c)=(21t,28t)$ なら $r=36t$ で $(A,G,B,D)=(6t,3t,8t,4t)$ となる。任意の正整数 $t$ に対する定理 family を参照。
- [比較](records/integration/rect_compare.txt) の $b\le1000$ では旧十分条件が198,819組、upper が追加148,193組、reverse_bound がさらに1,056組、by_split が追加259組に当たる。

再現用に `python3 -B verify.py reverse --kernel` でこの経路を、`python3 -B verify.py pair --kernel` で統合版を検査できる。pair では SquareNew と RectOpen で重なる有限格子や共通の因子の補題を1回だけ使い、RectBundle を生成する。単一の研究用入口と公式のファイル分割は別に管理している。

### 正方形の大きい3つのグリッド

元の [9×217×217](combined/Grid7.lean)、[11×441×441](combined/Grid9.lean)、[13×781×781](combined/Grid11.lean) の係数と行列の選び方を保持する。[再計算コード](finite/grid_replay.py) は元の配列を読み、441次、891次、1,573次の各小行列を復元し、法1009で逆行列の左右両方の積を検査する。[再計算結果](records/integration/grid_replay.txt) は外部検査のため、これだけでは Lean の結論には使えない。

初回の Grid7 は匿名メモリが5,898,024 KiBで保護停止した。Lean 内部で一括して逆行列を求める代替版 Light7 も6,520,452 KiBを観測した後、終了コード -9 で停止した。両方とも合格には数えない。

[行単位の検証定理](integration/Rows1009.lean) は、候補を与える側への正しさの仮定を置かない。各成分は10ビットで取り出し、39ビットごとの桁で行の積を表す。全行の検査が真であることから、法1009で右逆行列の存在を導く。[生成コード](finite/pack_grid.py) では8行ごとに独立な証明を生成する。検査済みのファイルは内容のハッシュで再利用される。

```bash
python3 -B verify.py rowproof --kernel
OPENBLAS_NUM_THREADS=1 python3 -B verify.py test7 --kernel
OPENBLAS_NUM_THREADS=1 python3 -B verify.py packet --kernel
OPENBLAS_NUM_THREADS=1 python3 -B verify.py combined --row-grid --kernel
```

test7 は先頭の8行、packet は3つのグリッド全体、combined --row-grid は正方形の統合原稿に適用する。行検証の定理、個々の数値証明、最終命題はそれぞれ別に確認する。

### 右逆行列の検査を軽くする変更

[MiniBase](integration/MiniBase.lean) は元のグリッドの行列要素と検査式だけを、係数体と行列のライブラリに依存する形で用意する。最終段階では元の DirectTransfer.surjective が要求する型と一致する必要がある。生成した MiniData7 は元の行列を変更せず、行番号の順列が互いに逆であることと、検査が全行を覆うことを含む。441次の先頭8行について [packet0 の公理](records/integration/MiniRow7B0.txt) を確認し、leanchecker でも再検査した。これだけで441行すべての結論は得られない。

[実行の記録](records/integration/grid_attempts.txt) にはメモリ使用量（RssAnon の標本最大値、KiB）と失敗も残す。より大きい2組では見積もり上のメモリを下げるため、候補逆行列の定義を16行ずつに分ける。この2組への適用の成功はまだ確認していない。

### 長方形の第2段階

[原稿の第3、4節](../../Workstreams/RECT-SHARED/2026-12-12/unbalanced-chain-complete-h2-paper/PROOF.md) に対応する [SecondaryArithmetic](integration/SecondaryArithmetic.lean) は、同じリポジトリの既存の7補題をそのまま再利用した。未使用の LocalParameters の import だけを必要な Mathlib の import に置き換えた。係数の選択後に必要となる次元、余り、偶奇の計算に限った検証である。再現には `python3 -B verify.py secondary --kernel` を使う。

[HighLow](integration/HighLow.lean) では第4.1、4.2節の反対角線上の和を行列積として計算した。HIGH では添字 $3,4,1$ に、LOW では入れ替えた添字 $2,1,0$ に $P_0,P_1,P_2$ を置く。短い経路で現れる LOW の余分な項を、$P_1=L P_2$ のとき第1の方程式を使って消せることも示した。middle は奇数の場合に加える係数の恒等式である。これは有限の摂動パラメータで最大階数を得る証明、および元の因子に戻す証明とは区別する。


### 第6節の分割と検査の再開

[PaperSplit](integration/PaperSplit.lean) では、長方形を幅 $b+1$ と $c-b-1$ に分ける。各ブロックの全射性を別々に立証し、元の SupportedGluing.two_blocks で共通の因子を選ぶ。$(b,c,r)=(94,130,163)$ では、幅95のブロックに119個、幅35のブロックに44個を割り当てる。第3因子を動かす接ベクトルについて、両ブロックは同じ163組の第1・第2因子を使う。

$b\le 1000$ までの比較は定理を使える範囲の例示である。全称命題の証明や達成率の推定には使えない。残りの OutsideSplit と正の商の枝については、紙面上の解析を Lean で証明する必要がある。

`python3 -B verify.py split --kernel` で分割を検査する。大規模な検査には --keep-going を付けると、失敗したファイルに依存しない検査を続行し、失敗と依存先未完了を別に集計する。いずれかが残れば終了コードは非ゼロになる。

### 残件と原稿の対応

[after_split の型と証明](integration/PaperSplit.lean) で長方形の公式命題と次の2条件の論理積が同値であることを検査した。下記の数値は各条件に入ることを調べる例であり、テンソルに対する反例ではない。

| 条件 | 計算例 | 原稿で対応する箇所 |
| --- | --- | --- |
| OutsideSplit | $b=34,c=46,r=58$。両方の商は0で、$(7b-4r)(4c-3r)=60>58$。$12b=408>406=7r$、$26b=884>870=15r$ のため、逆向きの構成も狭い帯の分割も直接使えない。 | [狭い帯への帰着の第5節](../../Workstreams/RECT-SHARED/2026-12-12/shared-pole-structured-repair-narrow-strip/PROOF.md)。帯内で localTest が成立しない場合には [非平衡鎖の第2～5節](../../Workstreams/RECT-SHARED/2026-12-12/unbalanced-chain-complete-h2-paper/PROOF.md) の階数と実際の因子による実現が要る。 |
| 正の商の枝 | $b=45,c=54,r=73$。$17=11+6$ と $19=16+3$ から商はともに1。$6(16-3)=78>73$。 | [狭い帯への帰着の第3、5節](../../Workstreams/RECT-SHARED/2026-12-12/shared-pole-structured-repair-narrow-strip/PROOF.md)。正の商での構造付き行列の階数、追加ラベルによる補正と元の接空間への移行が必要。 |

正方形の [既存の107組](../../Workstreams/SQUARE-H2/2026-12-13/complete-coverage/PROOF.md) の計算、[再利用する66組の対応表](finite/legacy66.csv)、個々の Lean 定理の検査を区別している。先頭8行の確認後、[FastRows](integration/FastRows.lean) では零成分の項を飛ばした計算と元の検査式の等しさを証明した。9～16行目はこの等式を使って検査した。17行目以降は個別の行を独立した宣言にしてから8行の定理にまとめる。

### 保存した記録の照合

次の2行はソースを生成し、成功を記録したモジュールのハッシュと公理の出力を照合する。Lean 自体の再実行には各節の検証コマンドを使う。

```bash
OPENBLAS_NUM_THREADS=1 python3 -B verify.py emit --sparse-grid
OPENBLAS_NUM_THREADS=1 python3 -B verify.py plan --row-grid
python3 -B records/integration/recheck.py .h2-build
```

### 追加で検査した範囲

- [第3～4節の連結版](combined/Secondary.lean) には次元の算術、核の制限、係数の選択、反対角線上の和をまとめた。[Contraction](integration/Contraction.lean) は主方程式 $A$ に $C$ を加えたときの階数増分を、$C$ を $\ker A$ に制限した写像の階数として示す。[MiddleChoice](integration/MiddleChoice.lean) は $\dim\ker A=\kappa$、$\dim\ker(A|_{\ker C})=\max(0,\kappa-N)$ のとき、任意の $w\le N$ について係数を選び $\min(\kappa,w)$ だけ階数を増やす。構造付き階数と摂動については次項のとおり。
- [FourierRepair](current/FourierRepair.lean) の joint_rank と specialize_template は既存の証明である。[ChainCore](combined/ChainCore.lean) の both_orientations はこれを用い、同じパラメータで HIGH・LOW について任意の $t\ge3$ と有限個の禁止値に対し、反対角線和の階数 $\min((h+k)n,hn+2hw+ew)$ を実現する。$e\le1$, $k,w>0$, $11k<3(2h+e)$, $11w<3n$ が必要。$t=3,4$ の補正も含む。projected_transfer は一次変分の射影への因数分解と次元の等式から元の摂動の最大階数を導く。経路行列については下記の unbalanced まで証明し、第5節で必要な実際の因子への接続を残している。再検査は `python3 -B verify.py chain --kernel`。
- [Axes](base/Axes.lean) の from24 は $24\le a\le m$、far は $21\le a,2a\le m$ を扱う。旧証明の消去計算が大きい5組では [segments.py](finite/segments.py) が元のピボット列を複数の区間に分割する。中間状態の候補は各区間で Lean が照合する。生成と照合の成否は区別し、成功したモジュールのみを記録する。
- [反対角線射影](integration/AntiProject.lean) と [経路行列](integration/PathProjection.lean) では既存の [RectOpen](base/RectOpen.lean) から PathPencil、CanonicalMatrix、PathDimensions の節をそのまま抽出して CorePath を検証する。[余核](integration/PathCoker.lean) の diag_exact は全交代和を並べた写像の核が元の経路行列の像に一致することを示し、diag_right_inverse がその全射性を保証する。[射影の係数](integration/PathEntries.lean) は HIGH・LOW の物理的な左右の順を保ち、長・短・中間の各ブロックごとに核の端点からの寄与を計算する。再検査は `python3 -B verify.py paths --kernel`。
- [非平衡鎖の連結版](combined/Unbalanced.lean) にはフーリエ構成から第4節の終わりと第5節のシフトまでを収めた。分割版は `python3 -B verify.py paths --kernel`、連結版は `python3 -B verify.py unbalanced --kernel` で検査する。成功を記録した版は [checked.json](records/integration/checked.json) を参照。
- [PathFamily](integration/PathFamily.lean) で左右の長さを指定し、平衡な2種類を含む全6種類のブロックについて核・余核の次元を計算する。[PathOutputs](integration/PathOutputs.lean) は射影前の各出力を構成する。[PathConstruction](integration/PathConstruction.lean) の unbalanced では入力空間の基底ごとにこの出力を与える線形写像を作り、例外値を避けて摂動後の経路行列が最大階数になることを証明した。[PathLift](integration/PathLift.lean) の full_pencil は、実際の補正が核から余核への同じ写像を与えれば適用できる。
- [Terminal](integration/Terminal.lean) は右の全経路に対して単一のシフトを構成し、長さ $t+1$ の経路の先頭に $t+2$ 乗を作用させると指定した終端列になることを示す。残るのは、この構成と実際の評価行列の関係である。具体的には単純スペクトルへの移行、左右で共通の節点を使う補間、未所有ラベルでの補正の実現と共有ラベルの対角条件が必要。ここまでの経路行列の定理だけで親命題を主張しない。
- [3極の同時補間](integration/ThirdPole.lean) では、スペクトルに対応する基底での係数を $1,\eta_b,\eta_b^{t+2}$ とする。既存の四次式の補間と分離を使って、任意の固定した左の3行列に対し、スペクトル表示の和の階数以上の実際の右側の係数行列を与える。シフトの対角化と左側の節点を同時に合わせる部分は別途必要。
- [単一ファイルの検査結果](records/integration/Unbalanced.txt) に全56件の公理検査の出力を収録した。[分割計算のテスト](test_segments.py) は元の行列データ、消去順、判定式、段数の一致を確認する。各区間を Lean が再検算することは別途必要である。
- [統合用の入口](integration/Joint85.lean) は両親命題の残条件を1つの同値式にまとめる。生成時は正方形と長方形で重複する4区間を SquareNew から1回だけ読み込む。検証状況は checked.json の記載を参照。分割した消去計算を再現するには `python3 -B verify.py segmented --kernel`。これは19組の再検証を含む。
- [Prefix7](integration/Prefix7.lean) は元の441次の小行列と候補逆行列との積について、先頭24行の全441列を証明する。残り417行と、別の891次・1573次の小行列については、ここでは全行の Lean 検証を主張しない。検査用の入力を作り直すには `OPENBLAS_NUM_THREADS=1 python3 -B verify.py prefix7 --kernel` を使う。
- [検査時の記録](records/integration/grid_attempts.txt) における Quick7B2 の初回失敗は、空の添字集合 Fin 0 で従属関数を構成する箇所にあった。要素を導入してから空集合の消去を適用し、残りの行の生成にも反映した。

## 第5節で左右の評価行列に移る手順

1. [PathAgreement](integration/PathAgreement.lean) の lift_on_basis により、追加方向については核の基底上で余核に射影した値を照合すればよい。基礎行列を左右いずれかの因子に持つ項は消える。
2. [PoleBridge](integration/PoleBridge.lean) の normalized_donor_data は、次数4のモニックな節点多項式から、追加の高い節点に対応する列の係数を計算する。two_plus_donors は各群の補助添字集合を変数とし、2極と追加の節点に対応するデータを同じ左の射影で指定する。仮定は節点の非零性・衝突の回避と、群数と追加点数の和が低い群数の2倍以下であることを含む。
3. [SpectralLine](integration/SpectralLine.lean) は相異なる非零の対角成分から出発する直線上で、任意の非零多項式の零点を避け、対角化できる行列を選ぶ。
4. [PowerTransfer](integration/PowerTransfer.lean) の perturb_shift は、3項全体の階数の下界を保つ多項式をこの直線上に作る。actual_for_any_shift は、任意のシフト H と固定した左行列3個について、右側の E, HE, H^(t+2)E を用いた和の階数以上を持つ実際の四次式の評価からの行列を得る。H 自体の対角化可能性は仮定しない。検査は `python3 -B verify.py power --kernel` と `python3 -B verify.py agreement --kernel`。

5. [SeparateDonors](integration/SeparateDonors.lean) の split_labels は任意個の追加列の左行列を第3極でまとめ、右の節点、最初の2極、左行列を固定したまま追加節点を相異なる非零値へ分離する。三つの極を持つ基準行列の階数を下界として保つ。Lean と leanchecker の両方で検証した。再現には `python3 -B verify.py donors --kernel` を使う。

これらの後で、PairedRepair と ActualPaths により同時に節点を選ぶ。対角条件と元の有限格子への接続は別に必要である。

## 正方形の3つの格子の検算

[元の証人を読み出す処理](finite/sparse_grid.py) は格子ごとに、元の主張に使われた小行列の行順を戻し、選ばなかった2列に対応する逆行列の行をゼロで埋める。[CellSparse](integration/CellSparse.lean) の sum_eq は元の格子の行和を、中心1項と各群2項に書き直す。各桁の積和と整数の積和の対応は桁あふれの条件を含めて証明した。Python の出力は候補データで、全行に対する等式を Lean が検証する。[CellLift](integration/CellLift.lean) は得られた有限体上の右逆から整数の正方積の行列式が非零であることを示し、同じ因子の複素数上の全射性を導く。

- `OPENBLAS_NUM_THREADS=1 python3 -B verify.py sparse7 --kernel` は441行の積と (9,217) の証人を検査する。891行と (11,441) には `sparse9`、1573行と (13,781) には `sparse11` を指定する。各回の検査で生成元と同じバイト列になることを [記録](records/integration/checked.json) と照合できる。
- `OPENBLAS_NUM_THREADS=1 python3 -B verify.py plan --sparse-grid` は3組を差し替えた版の規模だけを集計する。全体を実行するには `combined --sparse-grid --kernel` を使う。未検査の依存先があるため、このコマンドの成功は主張しない。
- この経路では旧版の MiniRow と Quick の残り全行の検算を要求しない。入力と出力の数学的な対応は sum_eq と cell_witness が担う。

## (13,23) の個別検算

[元の係数を使う生成手順](finite/cross_words.py) は以前の HeadCoreAnchor13_23Input から交差部分の係数を取り出す。添字対の順序を区別するため8群から56個の52次正方行列が得られる。[CrossWords](integration/CrossWords.lean) の fastTest_sound は、成分が指定した整数式に一致する行列に対し、行ごとの整数計算から有限体上の正しい積を得る。56組の整数計算は `OPENBLAS_NUM_THREADS=1 python3 -B verify.py wordchecks --kernel` で再現できる。元の行列の添字との対応づけは別に検査する。

[局所部分の検算](finite/local_products.py) は8つの471行1053列の行列をそれぞれ境界416列と共通637列に分ける。境界に対する左逆 U と、境界を消す55行の V を取り、共通部分に V を作用させて R を作る。共通の459行と R を重ねた899行637列に対する左逆が Z である。外部で行った積の検査の出力は [local_products.json](records/integration/local_products.json) に記録した。再現するには、同じ作業ディレクトリで verify.py の emit を実行後、`OPENBLAS_NUM_THREADS=1 python3 -B finite/local_products.py .h2-build` を使う。[RectProduct](integration/RectProduct.lean) で長方行列の積を検査する規則は Lean で検証した。個々の U, V, R, Z を使った積についてはこの外部検査だけでは証明としない。

[ProductBridge](integration/ProductBridge.lean) の packed_cross は元の crossMatrix の成分を計算用の整数式と照合する。packed_unit はその一致と全行の積の等式を使って、複素数上の可逆性を導く。local_by_products は境界と共通部分を含む局所系の核がゼロになるための4種類の積を明示する。これらの定理の再検査には `python3 -B verify.py products --kernel` を使う。
[データ生成の試験](test_products.py) は `OPENBLAS_NUM_THREADS=1 python3 -B test_products.py .h2-build` で実行する。8個の局所行列と共通行列について、生成順とは別に添字を列挙して各係数を比較し、保存した積の証人のダイジェストも照合する。

CrossVerified は元の pure 配列の3,224成分を digits の値と全件照合した上で、交差部分の全56行列について複素数上の可逆性を示す。原稿は [cross_words.py](finite/cross_words.py) で生成する。all_cross の [公理検査](records/integration/CrossVerified.txt) は許可された3公理のみである。再現には `OPENBLAS_NUM_THREADS=1 python3 -B verify.py crossverified --kernel` を使う。

[Head13Reduction](integration/Head13Reduction.lean) は、上の3,224成分を用いる元のデータについて、母行列を展開せず、8つの局所系に関する4種類の行列等式から BoundedSquare 13 23 を導く。reduce13 には Certificate が仮定として残る。照合済みの交差行列は仮定に含めていない。再現には `OPENBLAS_NUM_THREADS=1 python3 -B verify.py head13products --kernel` を使う。

[Head13Words](integration/Head13Words.lean) では U、V、R、Z の係数を整数にまとめたデータを使える。width_of_words は列ごとに整数判定が真なら上の Certificate が従い、さらに元の有界格子での結論が成立することを示す。この定理は `OPENBLAS_NUM_THREADS=1 python3 -B verify.py head13words --kernel` で再現できる。

[整数データの生成](finite/head_pack.py) は、上の作業ディレクトリに対して `OPENBLAS_NUM_THREADS=1 python3 -B finite/head_pack.py .h2-build` を実行する。大きな定数はこのときだけ生成される。生成時に逆変換して全成分を比較する。これで wordConditions の個別の等式が Lean で確認されたわけではなく、(13,23) は引き続き61組の表に含める。

[DonorProjection](integration/DonorProjection.lean) は、各経路の局所的な核ベクトルを全空間のベクトルとして明示的に埋め込む。emit_ker は元の全行列に掛けてゼロになることを、actual_anti は補正してから各受け手の対角成分を読むと原稿第4節の畳み込み係数と一致することを示す。再現には `python3 -B verify.py projection --kernel` を使う。

[AllProjections](integration/AllProjections.lean) では対角射影を全経路でまとめた。左の長さが t、右の長さが t+1 の組が入力のラベルである。出力のラベルは左の長さを l、右の長さを s として s≤d<l となる d を備えた経路対である。table_eq は全ての組について各係数が anti d C V であることを証明する。base_deficit で余核の次元を計算し、paths_of_table ではこの表の階数が核と余核の次元の小さい方に一致すると仮定して、補正後の全体行列が最大階数になることを示した。補正係数は指定された任意の有限集合を避けられる。再現には `python3 -B verify.py tablepaths --kernel` を使う。

[PathsToChart](integration/PathsToChart.lean) の chart_of_table は上の階数の仮定と2つの容量不等式から、節点が重複せず共有ラベルの割当てに適合し、selectedSum が最大階数を持つ実現を同時に与える。再現には `python3 -B verify.py chart --kernel` を使う。次に必要なのは実際の各経路長に対するこの表の階数の仮定を満たす C と V の指定、その共有ラベルでの対角条件、元の接空間および有限格子への移行である。

## 追加のカーネル検査と正方形の列検査

[依存の追加検査の記録](records/integration/closure-partial.txt) は、Mathlib を一度だけ読み込み、JointPaths のローカル依存を順に Lean.Environment.replay に渡したもの。12モジュールの再生が終わり、Cut4693 の途中で SIGKILL を受けた。その後、同じソースと olean のハッシュを確認し、Cut4693 だけを標準の leanchecker で再検査して終了コード0を確認した。これは標準の leanchecker による各最終モジュールの確認とは別の試験である。この記録だけで依存全体の再検査を主張することはできない。

[列検査の接続](integration/Head13Slices.lean) は (13,23) について by_columns を示す。416=32×13 と 637=49×13 を使い、finProdFinEquiv で全ての添字を取る。[生成スクリプト](finite/head_columns.py) は 8×(416+416+637)+637=12,389 列を953組に分けて判定する原稿を作る。組の内部でも1列ずつ別々の定理にし、各列の計算をカーネルが独立に評価できるようにした。積の最初の1列には検査済みの trialU を再利用する。25個の積の添字に重複も漏れもないことを `python3 -B test_columns.py` で確認できる。

- `OPENBLAS_NUM_THREADS=1 python3 -B verify.py head13slices --kernel` は検査結果から元の正方命題を導く一般補題を検査する。
- `OPENBLAS_NUM_THREADS=1 python3 -B verify.py head13trial --kernel` は [第1列の実データ検査](integration/Trial13.lean) を再現する。25,886,604バイトの Head13Data を Lean でビルドし、U のブロック0の列0を実際に計算して Lean と leanchecker の両方で検査した。この検査で通ったのは1列である。
- `OPENBLAS_NUM_THREADS=1 python3 -B verify.py head13first --kernel` は整数データを生成し、第1ブロックの U の積を試す。
- `OPENBLAS_NUM_THREADS=1 python3 -B verify.py head13complete --kernel --keep-going` は全25個の積と結論を試す。これは未完了の候補である。再生できるまで (13,23) を残り61組から除かない。
