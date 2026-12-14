# 正方形 H2 の証明書から親定理まで

対象は `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2`。長方形 H2 の分割案とは別に扱う。

[SeedAssembly.lean](../integration/SeedAssembly.lean) の `square_from_compact` は、各添字について `compactCheck` を要求する。この仮定を外すには、[既存の順序](pending61.csv) の各組について次の証明をつなぐ。

1. [テンプレートの比較](plane_compare.py) では選んだ行を長さ a のベクトルと短い平面成分に分ける。[局所証明](panel_source.py) では種からの係数の一致を示し、選んだ境界と中心のそれぞれについて、桁上がりのない積の比較から元の接行列の成分を復元する。局所境界の右逆と2種類のシューア積の検査結果を使う。
2. [核のブロック](scatter_rows.py) は、ラベルごとにピボット部分と単位ベクトルを加えた列で作る。選択した行をこの列が消すことを [制限の積](restrict_pages.py) とは独立に検査する。制限の積の全件合格だけでは、ラベル対応や右逆は確定しない。
3. [重み付け](weight_source.py) は、自由座標のうち同じラベルを持つ列をまとめて選択する。ラベルごとの重みは元の種 173 から求める。最終的な正方行列の成分の一致と、同じ整数配列で検証済みの右逆を結び付ける。
4. [各組の接続](closing_source.py) は行の順序、自由座標、部分行列、個々の証明を含む `SeedRecord` の存在証明を生成する。これに `record_closes` を適用する。小さな検査環境で使った `PanelBase` と `TWeight` は親定理には使用しない。

## 研究版の検証手順

`H2Integration` の下で実行する。WORK は Lean のプロジェクトファイルと検証済み数値モジュールを展開した作業ディレクトリとする。`Scatter.json`、`Restrict.json` と対応する数値原稿も使用する。検査用の一部の定義だけを含んだ軽量テストと本番の import は混在させない。

```bash
python3 -B finite/finish_square.py "$WORK" --index-only
python3 -B finite/verify_panels.py "$WORK" 8_33
python3 -B finite/verify_panels.py "$WORK" all
python3 -B finite/finish_square.py "$WORK"
```

最初のコマンドは寸法と種を含めた61組の順序の照合のみ。個別のビルドには `PanelSound`、`WeightProof`、`SeedRecord`、`SeedClosing` のプロジェクト版と数値の証明済みモジュールが必要になる。`verify_panels.py` はソースとプロジェクト内の依存関係、生成物、ログのハッシュ、一致するカーネル検査記録を調べて再利用する。計算の途中で一致しない記録は成功として数えない。最後のコマンドは61組の記録がそろうまで停止する。親定理の生成だけで公式チェッカー通過とはみなさない。

大きな import を繰り返す負担がある場合、[assemble_case.py](assemble_case.py) で `PanelSound` の後の同一の証明を1組分の原稿にまとめられる。複数の組をまとめるときは同じ補題の重複に注意する。

## まとめて検証する場合

[8, 33 のプロジェクト版](../records/integration/square_groups/Bundle8_33.lean) は、実際の `PanelSound` と数値モジュールを使い、共通補題 `record_closes` と `verified_8_33 : compactCheck 37` を含む。[公理出力](../records/integration/square_groups/Bundle8_33.txt) と [依存ハッシュ](../records/integration/square_groups/Bundle8_33.json) を保存する。全体の依存関係のカーネル検査の状況は [PanelSound の記録](../records/integration/panel_dependencies.json) も確認する。

[group_cases.py](group_cases.py) はこれを先頭のモジュールにし、次の組からは共通補題の定義を繰り返さない。`13_27` では16行以下の区間を結合して右逆を検証した既存の `CheckUnit` を再利用する。プロジェクト版の Lean 原稿と検証したオブジェクトを WORK に、数値原稿、生成物、ハッシュの検査記録、`Scatter.json` と `Restrict.json` を ROWS に置く。`LEAN_PATH` にはプロジェクトの外部依存が必要である。共通部分の3原稿は単独で読み込まず、WORK の `WeightProof.lean`、`SeedRecord.lean`、`SeedClosing.lean` から組み立てる。

```bash
python3 -B finite/test_group_cases.py
python3 -B finite/group_cases.py "$WORK" "$ROWS"
python3 -B finite/group_cases.py "$WORK" "$ROWS" 13_23 13_27 8_34 9_28
python3 -B finite/group_cases.py "$WORK" "$ROWS" --finish
```

3番目のコマンドと同じ方法で残りの組を重複なく検証する。`--finish` は61組の充足を確認し、各組の定理を参照して `all_cases` と `square_h2` を検証する。`--emit` で出力した原稿は未検証であり、合格の記録として利用しない。いずれも正方形の研究版だけを対象にする。

## 大きな積の検査

[ProductWindow.lean](../integration/ProductWindow.lean) の `glue` は隣接する行区間を結合し、`product` は先頭から全行を覆ったときに元の `productCheck` を導く。[product_windows.py](product_windows.py) は行の区間だけを分け、入力配列と結論を保つ。`schur_record.py --partial` を使うと、組全体が中断していても、証明済みの積だけを回収できる。区間を使った場合は結合の証明と入力配列を再生成し、共通補題のソース、オブジェクト、生成器の SHA-256 も照合する。

## 全61組の原稿の展開と数値検証の再開

[ハッシュ一覧](../records/integration/square_groups/README.md) と照合する。WORK はプロジェクトの各原稿を含むビルド先、ROWS は既存の行ブロックの原稿と記録を含む作業先、OUT は追加原稿の出力先とする。ROWS には `Units80–83`、`Align`、`Scatter`、`Restrict` 系と索引が必要である。`NumericRows`、`RectRows`、`Window`、`ProductWindow` の検証済みオブジェクトも ROWS に置く。実行時は固定の Lean ツールチェーンを PATH に置く。

```bash
R=records/integration/square_groups
export OPENBLAS_NUM_THREADS=1
python3 -B finite/seed_sources.py "$WORK" "$ROWS" "$OUT/program"
cmp "$OUT/program/seed_sources.json" "$R/seed_sources.json"
python3 -B finite/expand_numbers.py "$OUT/program/seed_sources.json" "$ROWS" "$OUT/extra" --expected "$R/number_sources.json"
python3 -B finite/number_audit.py "$ROWS" "$R/number_sources.json" "$OUT/progress.json" --resume
python3 -B finite/verify_numbers.py "$ROWS" "$OUT/extra" "$R/number_sources.json" "$OUT/progress.json" --lock "$WORK/arithmetic.lock"
```

最初の2つの生成器は Lean を実行しない。検証器は記録と実ファイルのハッシュを照合し、中断された場合にはソースと入力が一致する型検査済みのオブジェクトから再開する。`--keys` で組を指定できる。残りのある段階では終了コードが0にならない。各組の数値検査が通った後に `group_cases.py` で、その積と元の接行列の対応を証明する。

## 最終監査

[組ごとの監査](group_audit.py) は、プロジェクトの組の原稿を再生成し、定理名、添字、検証時の依存ハッシュ、Lean と leanchecker の記録、公理出力を照合する。`case_receipts.json` の `direct_case_replays` は各組の結合モジュールの検査数であり、共通の全依存が再検査済みという意味ではない。`--require-all` では61組、全数値記録、共通モジュールのカーネル検査、末尾の2モジュール、公式定義との比較がそろうまでエラーにする。

```bash
python3 -B finite/group_audit.py "$WORK" "$ROWS" "$OUT/cases.json"
python3 -B finite/group_audit.py "$WORK" "$ROWS" "$OUT/full.json" --require-all
```

公式リポジトリの `tools/check.sh` はこの監査と独立に実行する。

[FinIntervals.lean](../integration/FinIntervals.lean) の `join` と `close` は有限添字上の命題を、隣り合う行区間の検証へ分ける。範囲外の行を使わず元の添字を維持する。共通補題の [公理出力](../records/integration/FinIntervals.txt) は propext と Quot.sound のみ。[補助生成器](fin_intervals.py) はメモリ消費が大きい場合に `RowsAgree` と `weightedRows` の部分を区間証明に替えた原稿を別に出力する。標準原稿の検査結果をこの版へ流用しない。

## 数値証明の再構成と疎行列の検証

再開時は [SparseDot.lean](../integration/SparseDot.lean) も共通の `Window` に対してビルドし、Lean と leanchecker の両方の完了後にそのオブジェクトを ROWS から参照できるようにする。検査済みの証明書があるときは、そのハッシュが対応する原稿のものか確認する。新方式の原稿を作る際に未検証の旧境界原稿が残っている場合は、別の出力先を使い、元データを保持しておく。

`expand_numbers.py --expected` は新旧の生成方法をハッシュで区別する。次の検査で全116個の変更前後の証明本体を同一の入力から再構成し、641件を含む両版の目録が一致することを確認する。これは Lean の検査を代替しない。

```bash
python3 -B finite/audit_sparse_upgrade.py "$R" "$ROWS" "$OUT/extra"
```

`verify_numbers.py --modules` で個別モジュールを指定できる。同時に複数の検証を行う場合は、各プロセスに別の検証記録の出力先を指定し、同一モジュールを重ねて処理しない。全体の検証記録は処理後に `number_audit.py` で集計する。

さらに `LinearDot.lean` は `ProductWindow` と `Window` を読み込む。疎行列の補題と同様に、検証済みのオブジェクトを ROWS から参照できるようにする。`audit_sparse_upgrade.py` は最新の目録から `linear_upgrade.json` の264個を元に戻し、次に `sparse_upgrade.json` の116個を元に戻す。どちらもハッシュの一致と順方向の再生成を確認する。`expand_numbers.py` の `--expected` には、同じフォルダに両変更記録がある `number_sources.json` を渡す。

`TreeDot.lean` は `SparseDot` と `LinearDot` が必要である。最新の目録では、`tree_upgrade.json` の115個を元に戻した後に、残りの変更記録を逆順で適用して原稿を照合する。数値検査の再開時には、この3つの共通オブジェクトの SHA-256 も確認する。

### パネル行の照合

[PanelWalk.lean](../integration/PanelWalk.lean) はラベルと対応する二つの行を同時に読み取り、任意の有限添字に同じ述語が成り立つことを導く。既定値も `Array` の元の式に合わせる。`PanelWalk` をビルドし、`group_cases.py` に `--walk` を付けて新規の組に適用する。検査済みの組は保存したソースに応じて元の生成方法を用いる。途中で leanchecker が終了した場合、`*.elaborated.json` の各ハッシュが一致したときだけ、公理監査をやり直した上でカーネル検査を再開する。`*.group.json` はカーネルの検査まで成功した場合に限り作る。

共通依存のうち Lean 環境での再検査しか記録されていないものは、[replay_panel.py](../records/integration/replay_panel.py) を使って標準の leanchecker で再検査できる。`--plan` は対象を列挙する。実行時はソース、オブジェクト、Lean の版、呼び出した対象名と出力を照合する。バッチで一件でも失敗した場合はそのバッチを合格として記録しない。

### 数値検査の完了に合わせて組を検査する

[ready_cases.py](ready_cases.py) は各組に必要な直接の数値入力を、実ファイルとハッシュの照合を通った検査記録に結び付ける。パネルを含む組の検査が完了したもの、数値検査だけが完了したもの、数値の未完了分があるものを区別する。

```bash
python3 -B finite/ready_cases.py "$WORK" "$ROWS" "$OUT/ready.json"
python3 -B finite/ready_cases.py "$WORK" "$ROWS" "$OUT/ready.json" --run --lock "$WORK/arithmetic.lock"
```

1つ目は検証可能な組を列挙するだけである。2つ目は検証可能な組を調べて、パネル、重み、結合を検査する。並行実行で既に他の組に割り当てているものは `--reserve` で指定する。実行する組数は `--max-cases` で指定できる。未処理の組が残るときは終了コード1になる。61組の記録があれば最終接続を検査する。ここで作る進行表は提出証拠には使わず、`group_audit.py --require-all` と公式チェッカーを別途実行する。

### 走査を32行ずつ検査する場合

既存の組に記録があれば対応する原稿を復元する。新しい組は次のコマンドで、隣接する区間を結合する証明を生成できる。検査用ディレクトリには PanelWalk、PanelSplit、FinIntervals のソースと検証済みのオブジェクトを置く。

```bash
python3 -B finite/segmented_catalog.py "$WORK" "$NUMBERS" "$SEGMENTED"
cmp "$SEGMENTED/segmented_sources.json" records/integration/square_groups/segmented_sources.json
python3 -B finite/ready_cases.py "$WORK" "$NUMBERS" "$RESULTS/queue.json" --run --segmented --lock "$RESULTS/lean.lock"
```

最初の2行は原稿の比較だけを行う。3行目が計算の済んだ組を検証する。1組でも足りなければ親定理の完成を記録しない。従来の原稿を使って検証した組については、区間分割版の検証に成功したという意味を持たない。

### 列分割と4項のまとめ読み

標準の数値作業ディレクトリを保存したまま、列分割または4項のまとめ読みで検証済みの数値命題だけを差し替えた参照用ディレクトリを作れる。ORIGINALS は number_sources.json に一致する元の数値原稿、BANDS は別方式を検証する場所、WORK は検査済み一般補題のある場所とする。別方式でも元のファイル名と同じ名前を使う。

[ChunkDot](../integration/ChunkDot.lean) の run_eq では、右辺のリストを4要素ずつ取り出し、左辺の10ビットの桁を4個読み、残りを40ビットずらして再帰する。任意の開始位置と末尾の長さ0、1、2、3を含めて LinearDot.run と一致する。各表の x.size と積の内側の次元の一致は証明書内で検証する。各行区間の検査を Interval.glue で結合し、従来と同じ check または productCheck に戻す。

以下は [採用する別証明の記録](../records/integration/square_groups/band_receipts.json) を使う。引数なしの選択は、記録済みの全対象を記録された方式で検査する。新規の対象だけを処理するときは --chunks または --bands に続けてモジュール名を指定できる。--emit-only は検証しない。

```bash
python3 -B finite/verify_variants.py "$ORIGINALS" "$BANDS" --helpers "$NUMBERS" "$WORK" --results "$RESULTS/variants.json"
cmp "$RESULTS/variants.json" records/integration/square_groups/band_receipts.json
python3 -B finite/band_union.py "$ORIGINALS" "$NUMBERS" "$BANDS" "$MIXED" --helpers "$BANDS" "$NUMBERS" "$WORK"
cmp "$MIXED/catalog/combined.json" records/integration/square_groups/combined.json
python3 -B finite/group_audit.py "$WORK" "$MIXED/numbers" "$RESULTS/cases.json" --mixed "$MIXED/catalog"
```

対象のファイルを再生成してバイト単位で比較し、Lean のフラグ、補題のソースとオブジェクト、型検査の生成物、公理のログ、leanchecker の対象を確認する。中断した場合は、入力が一致する型検査記録だけを再利用する。別の生成物を検証した場合にはローカルで新しい記録を作り、異なるハッシュの成功記録を流用しない。提出の判定には親定理と上流の環境での検査が別途必要である。

### 最後の二つの成分比較を小分けにする場合

`--partition` はパネルと重みの区間分割に加えて、選んだピボットと残余の成分を照合する。既にプロジェクトで確認した基準の 8×33×33 はそのまま読み込む。残る60組では、テンプレート数を n、検査行数を r、残余列数を u とすれば、ピボットと残余の比較はそれぞれ nr(ah²−u) 回と nru 回になる。13×258×258 の残余に限って1行の比較が 11×376 = 4,136 回となる。外側の添字をテンプレートにすると1枚当たり 3×376 = 1,128 回で、3枚をまとめても3,384回に収まる。

```bash
python3 -B finite/partition_catalog.py "$SEGMENTED" "$PARTITIONS" --project "$WORK" --numbers "$NUMBERS"
cmp "$PARTITIONS/partition_sources.json" records/integration/square_groups/partition_sources.json
python3 -B finite/ready_cases.py "$WORK" "$NUMBERS" "$RESULTS/queue.json" --run --partition --lock "$RESULTS/lean.lock"
```

[区間の記録](../records/integration/square_groups/partition_sources.json) は、60組の計2,585,407回の比較を1,809個の区間に分ける。1区間で最大3,396回である。区間の数と長さから計算した比較回数は Lean のハートビートを表さない。[テンプレート単位の試験](../records/integration/square_groups/Template8_33_trial.json) は抽出した定義を使って結合方法を小さい入力で試したもので、全体の検証済み組数に加算しない。

### 積の右辺も4桁ずつ評価する場合

[TargetChunks](../integration/TargetChunks.lean) は、積の右辺の読み取りを4桁ずつにまとめる。右辺は各桁を1009で剰余化して39ビットずつ配置する。末尾の桁数を w % 4 とし、任意の幅 w で元の targetBits と一致する。行列積を扱う場合は verify_variants.py の `--targets` に対象の名前を指定する。[展開した12件](../records/integration/square_groups/target_chunks.json) は生成確認用であり、検査に通ったものだけを [数値検証の記録](../records/integration/square_groups/band_receipts.json) に採録する。
