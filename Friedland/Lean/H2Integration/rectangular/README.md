# 長方形 H2 の検査範囲

対象は `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2`。正方形 H2 には別の提出ファイルが必要である。

## 研究版と提出版

分割済みの研究版では元のラベルの一致を対角検査に変換し、残余空間上で読み取り行列を動かす。右側で使う共有極は左側でも同じ値を使い、左の係数は極によらず一組に固定する。

- [長方形の既存原稿](../../../Workstreams/RECT-SHARED/2026-12-12/shared-pole-structured-repair-narrow-strip/PROOF.md) の第2節に対応するのが `terminal_table`、`model_inverse`、`sample_open`、`prescribe_all` である。左の階数条件と補間を同じ重みで成立させる。
- [StructuredResponse](../integration/StructuredResponse.lean) は第3節の二つの向きについて補間に使える極の本数と応答の階数を同時に扱う。
- `motion_lift` で対角検査の核に制限した単射性と積み重ねた行列の階数を両立させる。`opposite_done` から `rectangular_h2` までが親への接続である。
- [StripComplete](../integration/StripComplete.lean) の `liftRemaining` と [ExtraComplete](../integration/ExtraComplete.lean) の `extra_done` はここでも再使用する。

固有の各モジュールについて [記録](../records/integration/checked.json) の Lean と leanchecker を区別する。上流から転記した親定義で検証した研究版の記録は、本来の import に対する公式判定とは独立である。

## 提出用のサイズ検査

[生成スクリプト](assemble_parent.py) は研究版の依存順でまとめ、ローカル記法を展開し、親に必要な import と `OMA.solution` を付ける。対象の版を用意した環境では H2Integration をカレントディレクトリとして次のように使う。

```bash
python3 -B verify.py plan --sparse-grid --build /tmp/friedland-build
python3 -B rectangular/assemble_parent.py /tmp/friedland-build /tmp/rectangular-only --upstream /path/to/open-math-agents
```

[記録](rectangular_parent.json) のとおり現行の単一ファイルは 512 KiB を超える。ツールの終了値 1 はサイズ段階での却下を表す。変換後の原稿には未検証の部分があり、公式チェッカーによる Lean 合格を意味しない。

[親の分割候補](../partial/reductions/) の長方形 R2 のうち、正の商の子 R2.H3 に対する [追加分割](reductions/) では、左の長い群の数を a、短い群の数を g として 4g ≤ 3a と 3a < 4g に分ける。[静的検査](positive_split.json) には同じ R2 を配置した。子の証明の合格、上流へのマージ、親の受理は含まれない。

## 親の型と公理

[分離検査の出力](isolated_guard.log) は [ReviewEndpoint](ReviewEndpoint.lean) の `OMA.solution` と、正の商に対する分割定理の両方について `OMA guard: ok` を記録している。依存する公理はどちらも `propext`、`Classical.choice`、`Quot.sound`。検査時には PoleLimit、BasisLimit、NumericSound を読み込んだ Lean 環境に StructuredResponse と RectangularH2 の本文を入れた。検査用の親定義は UpBoth、ガードは BothReductions から読み込んでいる。

```bash
python3 -B rectangular/check_guard.py --checkout /path/to/open-math-agents
```

このコマンドは既存の検査入力と記録のハッシュ、親の転記、ガードの実装を照合する。対象モジュールをコンパイル済みで Mathlib への LEAN_PATH を設定した環境では、さらに `--lean /tmp/friedland-build` を追加すると検査用原稿を再構成して Lean を起動する。

[PositiveEndpoints](PositiveEndpoints.lean) は分割後の二つの主張について、余分なラベルを用いる証明と共有極からの証明を個別に書き下した研究版である。上記の親と分割定理に対するガード検査には、この二つの証明は含まれない。

### 正の商をさらに分割する場合

[PositiveSplit](PositiveSplit.lean) の H1 を [ExtraBranches](ExtraBranches.lean) で4つ、H2 を [PoleBranches](PoleBranches.lean) で3つに分けた。これらは親命題を別モジュールから参照する作業原稿である。2つの分割そのものに対する静的検査は [H1 側](extra_split.json) と [H2 側](pole_split.json) に保存している。[個別の出力](branch_tests.json) は読み込み済み環境で検査した定理の公理一覧である。分割元を同じファイルに定義した試行では親のガードが失敗しており、個別の出力には分割後の全ファイルのガードや公式の受理判定を含めない。

### 再生成と静的検査

```bash
python3 -B rectangular/assemble_pieces.py /tmp/friedland-build /tmp/rect-parts --upstream /path/to/open-math-agents
```

[生成規則](pieces.json) で元の証明から宣言を選択し、[静的検査結果](slice_lint.json) の7本を再現できる。最後の2本はローカルの名前空間も短縮した。個別の原稿では親の検査時と異なる名前空間の解決、属性、暗黙の引数、使用しない宣言の除去等について Lean での再検査が必要である。公式チェック済みの成果としては数えない。

### 商が 0 の場合

[FloorBranches](FloorBranches.lean) では、紙面証明の3領域に対応させて `15*r≤26*b`、`26*b<15*r ∧ 4*r<7*b`、`7*b≤4*r` の順に、余分なラベル、狭い帯の持ち上げ、商が 0 の直接構成を適用する。[分割の静的検査](floor_split.json) と各証明の検証は区別する。

## 長方形の分割案を一括で再現する

[分割原稿の検査表](route.json) の対象は長方形のみ。親からたどって8件の分割と18件の証明原稿がある。各段階のファイル名、直接の親、バイト数、SHA-256 と祖先も含むハッシュを記録した。商が 0 の場合は [10本の出力](zero_slice_lint.json) がある。共有ラベルを使うブロックでは [補正行列と持ち上げ](zero_deep.lean) に分離した。これらの提出用の切り出しは実験中である。

```bash
python3 -B rectangular/route.py /tmp/friedland-build /tmp/friedland-rect --upstream /path/to/open-math-agents --reuse rectangular/route.json
```

`--reuse` を省くと全件で上流の静的検査を実行する。上流の入力は記録した Git blob と一致することを要求する。静的検査で組み合わせがそろっていても、個々の Lean ファイルの型検査、カーネル検査と正式な提出可否は別に確認する必要がある。上流で未登録の分割は順に処理する必要があるため、26件がこのまま一括で受理されるという意味でもない。

## 研究版の最終定理

[RectangularH2.lean](../integration/RectangularH2.lean) の `rectangular_h2` は `rect_from_motion opposite_done` で、型は `OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2`。追加の構成仮定はない。Lean 4.33.1 での [最終公理出力](../records/integration/RectangularH2.txt) は propext、Classical.choice、Quot.sound だけを示す。

[検証結果](../records/integration/rectangular_dependencies.json) ではプロジェクト固有の全67モジュールで Lean と leanchecker が完了している。保存したソースおよび生成物の SHA-256 と、64件の公理ログを [照合した](../records/integration/rectangular_closure.txt)。公理ログの件数はファイル単位で数える。この検査には上流依存全体の再構築を含めない。実際に検証した生成物を保持している環境では次で再照合できる。

```bash
python3 -B records/integration/closure.py /tmp/friedland-build RectangularH2 --objects
python3 -B rectangular/check_guard.py --checkout /path/to/open-math-agents
```

[分割時の補題の検査出力](floor_tests.json) では共通床の3領域への分岐、ブロックの結合、補正表の存在と持ち上げを含む14宣言について、既存の研究用モジュールを読み込んだ Lean の環境で公理を調べた。正の商の結合の枝については別の名前空間に移して宣言の不足を調べ、`OMA.solution` の公理を調べた。公式の依存関係だけを用いたファイル単位の再検証はこの記録には含めない。

## 分割案の全検査を再開する手順

[full_route.py](full_route.py) は承認済みの上流入力と原稿のハッシュを確認する。各親が通った後で子ごとに `tools/check.sh` を呼ぶ。`OMA_FC` は固定版の formal-conjectures の検証用チェックアウトとする。引数の2番目には `route.py` で作った原稿のディレクトリ、3番目には実行記録の保存先を指定する。

```bash
python3 -B rectangular/full_route.py "$UPSTREAM" "$RECT_DRAFTS" "$RESULTS" --prepare-only
python3 -B rectangular/full_route.py "$UPSTREAM" "$RECT_DRAFTS" "$RESULTS"
```

最初のコマンドは入力の照合だけを行う。2番目は終了コード0かつ対象ファイルの判定が `accepted` の場合にのみ、そのファイルを合格とする。上流、親までの連鎖、Lean 版、依存ファイルの照合に失敗した記録は再利用しない。このローカル検査は PR を作成しない。

[公式スクリプトの実行記録](root_fault.json) は最初の分割 `R2` の検査。上流の共通祖先 `R1.H2.R2` を構築中に Lean が終了コード137で停止した。スクリプトの終了コードは2、判定は `fault` で、提出原稿の本検査には到達しなかった。

[上流モジュールの再試行](ancestor_retry.json) では、対象の Git blob を照合し、同じ Lean ソースを単一スレッドでビルドした。692秒後に Lake は1、Lean は137で終了した。このモジュールは両 H2 が共有する。研究用の分割検査や、定義だけを転記した環境での合格でこの工程を置き換えない。

### 研究版での分割後の検査

[test_steps.py](test_steps.py) は、本番での上流ビルドが停止しても、分割後の原稿を単独に近い環境で試験できるようにする。最上位では検証済みの `UpBoth` と `BothReductions` を使う。次の段階では親の import を研究用のモジュールに差し替えて、原稿本体、`#oma_guard`、公理と leanchecker の検査を行う。元の上流を読む公式スクリプトの合格とは区別する。

```bash
python3 -B rectangular/test_steps.py "$WORK" "$RECT_DRAFTS" "$ISOLATED"
```

標準では分割だけを検査し、`--proofs` を付けた場合に個別の証明原稿も試験する。個別の結果を公式検証の記録に転用しない。

[分割の検査記録](isolated_steps.json) の `reused_root` は検査済みの一次分割を使用したことを示す。子では研究用の親モジュールに差し替えた後の SHA-256、型のガード、公理の出力、オブジェクトとカーネル検査ログの SHA-256 を保存する。`--lock` に共通のロックファイルを指定すれば、分割1件ごとに他の大きな検証と実行時間が重ならないようにできる。

既に終わった分割の記録をまとめるときは、空の検査ディレクトリと各検査の出力先を次のように指定する。

```bash
python3 -B rectangular/test_steps.py "$WORK" "$RECT_DRAFTS" "$MERGED" --proofs --only-checked --reuse "$REDUCTIONS" --reuse "$STRIP"
```

この処理は保存された研究環境での結果だけを照合する。親子のつながり、定理名、親オブジェクト、入力原稿、公理出力、カーネル検査記録が違う場合は失敗する。実行中に型検査と公理監査までが完了した場合は、その組を `.elaborated.json` に退避する。再開時に同一入力とオブジェクトを確認できるときは、独立のカーネル検査だけを行う。退避した段階の結果は合格数に含めない。

### 狭い領域の原稿の切り出し

元の研究版にある宣言を分割すると、使う補題がなくなった選択的な `open`、`Input` の宣言がない節の末尾の変数、適用先の宣言がない `variable [NeZero A] in` が残る場合があった。最後のコマンドは次の `end` の解釈を変え、`OMA.solution` が意図した名前空間に現れない原因になった。[生成処理](assemble_pieces.py) と[回帰テスト](test_assembly.py)では、後続の宣言や参照が残っている場合にこれらの行を保存する。変更対象は共通床の R1.H4 と R1.H3.R1 の2つの子である。更新した3件を上流の静的検査に再度通した。Lean 検証の完了は [個別記録](isolated_steps.json) に成功した対象だけを含める。
