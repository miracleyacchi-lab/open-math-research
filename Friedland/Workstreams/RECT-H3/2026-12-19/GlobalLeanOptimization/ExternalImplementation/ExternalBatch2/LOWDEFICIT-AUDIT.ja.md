# LOWDEFICIT / EARLY 外部原稿の一括監査

## LOWDEFICIT

受領したユーザーの貼り付け本文から LongSecond / LongThird の最終 Lean ブロックをそのまま抽出し、`external-unverified` に分離。出所は今回の指定原稿であり、元の GitHub 研究定理ではない。

- **置換・再利用**: 端点の Strict、第三ギャップ条件、欠損の一致は `LowDeficitInterval127.live_iff` に相当する宣言（完全修飾名は `RectangularH3.LowDeficit127.live_iff`）。`expected=a*b-e` と差の上下界だけを短い算術で付け足す。下降輸送は既存の `RectangularH3.LowDeficit127.concrete_grid_from_live_point`。両 `grid_of_witness` は未供給の GridSpan を引数に取るため、既存輸送との読み合わせには使えるが、証人の新規成果ではない。
- **LongSecond**: `deficit_lt_c` は `long_of_low_deficit` の exact な上界 (E≤3b) を供給してから使う。スロット補題は式 `(a-(9+1))*T` と `(a-10)*T` を `omega` が別変数にしたため `change` で一致させる。数学的仮定・結論を追加せず、未使用引数はアンダースコアを付けて型を維持。
- **LongThird**: 原稿の `excess_ge_three` は切り捨てのため一般の自然数上では偽。反例は `a=b=0, E=1`。補題に `2≤a+b` を足し、端点にすでにある `13≤a` から供給した。端点の型は変更していない。いずれも実配置・右手の GridSpan を作る定理ではない。
- **L+2〜L+6 は資料欠落であって数学・Leanソースの欠落ではない**: 固定 `d367950139538e540e52769a5f49dd9bf3ef0db7` の `Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave42/Sixth/DependencyDelta/src/Early45Terminal.lean:252` に `RectangularH3.AxisGraph.Many.strict_through_sixth (H : Strict a b c) (hE : deficit a b c ≤ L a b + 6) : GridSpan a b c (expected a b c)`。 `LeanWave87/SmallDeficit87.lean:67` の `exact_split` はこの実定理を直接消費する。strict保存ログ exit0、61.24s、2,257,912KiB。独立の保存記録は未確認。967ソース復元資料、チェックサム、581 base・85 archive部品の照合は確認済み。fresh replayに必要な `Early45Terminal` の4直importの既存oleanがない。第六帯を別実装しない。
- **残存**: LongSecond `L+6<E≤2b`、LongThird `E>L+6 ∧ 2b<E≤3b` の実配置を供給する。Geminiが作業中のWIDTHFREE_SECOND・HIGHERの追加実装は割り当てを変更しない。

固定版のソースpinは `LOWDEFICIT-PINS.tsv` 参照。外部コード側のimportは使用する宣言を確認した上で `LowDeficitProjection127` までに縮小し、無関係なNodal閉包を要求しない。

## EARLY Gap2

別チャットで添付の所在は確認したが、このタスクからファイル本文を読む権限が確認できず、原稿そのものの保存・照合・採用は行っていない。ユーザー報告の seed 7 / base 873 / 数値残差階数61を、Leanの実配置の証明として数えない。`hfront`・`hcharge_mem`・`hdrift_eq`・`hright` は原稿レビューの焦点。mod p の代表元と複素実微分を同一視せず、同じ整数の実行列を両体へ写すか、分母非零を示して既存の輸送を使う。受け手0の物理列→商はGeminiに割り当て済み。
