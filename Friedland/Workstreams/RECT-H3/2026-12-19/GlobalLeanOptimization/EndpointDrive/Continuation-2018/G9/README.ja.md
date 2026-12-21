# 20:18 — 一般G9、G7の原ラベルを固定した有限有理パス

旧受付は変更していない。合格対象は `*.accepted` が存在し、その
ソース・オブジェクト・strict/独立Kログ・guard が一致するもののみ。
この段階に無条件 GridSpan、最新公式根からの除外、新しい個別端点はない。

実装は、19:20に22秒で止まった一つの巨大な存在命題を、固定された
右余剰ピボットごとのデータ・原特化での読戻し・有限族の選択へ分離する。
右の追加自由変数はピボット以外の既存補集合のラベルであり、左因子・旧有理座標は
元の環準同型で保持される。右余剰ピボットは同じ元の U/V 枠・
同じ stacked matrix について非消滅を示して選ぶ。
4枝の局所ドメインは m、m+l、m+r、(m+l)+k。独立に値を標本化しない。

以前の実接空間への最終消費者の未供給条件（同値な概略）:
`hzero : Function.Surjective ((g9LiteralStarMatrix x y base extra order picks).map (eval (fun _ => 0))).mulVec`。
有限 rank の初期チャートおよび一ステップの測定を全ラベルに帰納合成し、
original centre、原行・列の補集合、同一共有橋の費用をG8の次元予算に渡し、
実G2の最終階数を原行列で供給する必要がある。固定例や計算だけで
この入力は供給されない。

再開: workspace root から `verify-sequence.sh "$PWD" <未受理module...>`。
既合格はハッシュのみ照合。共有同一flock下、strict通常Lean -j1 -M3350
warningAsError 22秒、独立leanchecker -v 17秒、MemAvailable≥4,450,000 KiB。
`1920-PINS`、`UPSTREAM-PINS`、`OBJECT-PINS`、`TOOLCHAIN-PINS` を維持。

固定原ピボットコード `G7LiteralFixedPivot I J p q` は有限で、G7の先行
二中心の3テストと右stackedの1テストを同一の分母で反転できる
（`g7_fixed_literal_pivot_open`）。自由変数を増やさない。コードが空の
チャートは実被覆に不要なので、最終投影への直前に `d ≠ 0` の
部分型に制限できる。実被覆の選択で得られる `eval t d ≠ 0` がそこで
`d ≠ 0` も供給する。これは全ての生成チャートが bad であるとの
不必要な追加仮定を回避するための実装方針であり、まだ一般の本定理ではない。

Strict 22秒停止を診断するため、固定右ピボットの大きな型だけ
maxHeartbeats を下げた試行では、依存する `g7PathEval ... (F.y i)` の
型推論 `whnf` が停止点と判明した（`fixed-slot-attempt2.log`）。
メモリ例外・数学的矛盾ではない。明示化した型付き `let f` の方式を
次の実装とし、上限の引上げで解決しない。

完全な一ステップは、現在の原幅を A×B、双線型形式の rank を r₀、
以前の選択済み中心ランクを p,q、残りの結合を d₀=r₀−p−q とすると、
四枝の残余枠 0,d₀,d₀,2d₀−1 に、元の中心係数 p+q と元の
両補集合 (A−r₀)+(B−r₀) を加える。最後の枝は補集合の対角係数が
非零のときしか選ばれないので d₀≥1。まだ全列に対してその上界を
合成した定理ではない。全接続では元の (N) と (X/Y) を各
`G` で運び、同じ分母の点で読戻し、物理ラベルごとの次ステップを作る。
中心係数とraw補集合の再構成候補は `ThirdG7CentrePairLifts2018.lean`、
`ThirdG7PairedRawLifts2018.lean`。別途、受理印がない限りこの部分
もコード候補のみである。

追記: 型付き `let f` は実際に固定右ピボット本体の型・証明を
0.577秒で elaboration し、標準3公理を出した
（`ThirdG7PairedAtFixedSlot2018.diag3.log`）。診断用 `trace`
が unused tactic 警告になり、warningAsError によりその試行は exit 1。
診断のみを除いた最終ソースを別に保存し、Strict/独立Kは別途判定する。

この区切りでは、診断を除いた固定スロット版は共有lease 65秒待機
（exit75）、tapeの先頭を含むlift系列は100秒の共有lease待機（exit75）
で未実行。既に成功したオブジェクトの再走はしない。再開は
`verify-sequence.sh "$PWD" ThirdG7PairedAtFixedSlot2018 ThirdG7FinitePairedSlots2018 ThirdG7FourResidualFamily2018`。
もう一方の実接続に必要になった場合のみ
`ThirdG7PairedSlotTape2018 ThirdG7PairedRawLifts2018 ThirdG7CentrePairLifts2018`
を検証する。すべての失敗証拠を保持し、未実行をLeanエラーに数えない。
