# 01:13 継続：第三ギャップの一般 G9/G2 と V24 W.2

第三ギャップの端点の再検証なし。今回の厳格Lean・独立カーネル合格は acceptance.tsv と各 .accepted の完全一致を基準にする。strict-ok のみ、エラーログ、ソースのみは独立合格として扱わない。原本に Git 書込みなし。Guard は従来通り Lean 4.33.1, strict -j1 -M3350/warningAsError/22秒、独立 leanchecker -v/17秒、共有ロックと 4,450,000 KiB の床を維持。標準3公理以外を許可しない。

## V24 原文の照合と採用条件

今回受領した `h3-paper-0113-input/v24/Friedland-V24.tex` 13378–13397 行の継承 W.2 を照合。左ラベルを群に分け、各右ラベルの全近傍が単一の左群にある片側方式であり、0027 の両側・橋損失タグ付き DP と同一ではない。階数 k の悪い形式 F に対し、各左群で Fᵀx_i が先行像の階数を増す位置をマーク。マーク時は当該左ラベルの元の次数、非マーク時は直前階数 p に応じ k−p を課金する。各 raw 左接頭辞が最大階数なら、像階数 p は min(j,A)−(A−k) 以上。非マーク点は選んだ実像張成の逆像内で A−k+p スロットで復元、各右ラベルは自分のマーク近傍の消滅条件を B−#近傍スロットで復元する。各右ラベルでマーク近傍が独立という一群条件が必要。同じ辺を重複計上しない。DP の抽象最適値は実ラベル列での費用の下界であり、最小経路の物理的実現性は主張しない。W.2 結論の十分条件はすべての非零階数 k で T_k≥k(A+B−k) である。一点・単一レコードの局所階数からこの十分条件や同一実配置の非消滅を推論しない。

## 今回の合格の意味（一覧は acceptance.tsv）

- `ThirdG8ExactBookJoin0027` は同一ラベルの有限繊維について DP 費用を集約し、特別な橋費用を一度だけ足す。
- `ThirdG8OriginalPivotProjection0027` は同じ正規化形式の原行・列のピボット非零を明示した上で原 raw 環への有限 chart 射影。hBudget（実ラベルの次元和の厳密不等式）は依然として仮定。
- `ThirdG8DPOriginalProjection0027` はその原座標で例外多項式を得る。hBook（全 occupied guarded case を同じ台帳で被覆）と厳密 DP 予算は供給していない。
- `ThirdW2MarkedDP0113` は V24 W.2 の prefix 制約付きマーク DP。実物理費用を別に読む必要がある。
- `ThirdW2ActualPrefix0113` は実接頭辞の最大階数から像階数の下界を rank-nullity で導く。
- `ThirdW2RightChart0113` は実マーク近傍の一つの非零 minor から元の右係数を読戻す有理 chart。
- `ThirdW2UnmarkedChart0113` は実先行像 span の非マーク左因子を A−k+p スロットで復元する。
- `ThirdW2ActualAppend0113` は上記実左右チャートの同一 raw ラベル追加。以前の座標を変更しない。

## 残り

各階数 k の全実 bad roster を覆う正規化形式（k(A+B−k)−1 スロット）と、時系列マーク判定に整合する左右有限チャート族の合成、原 G7/G8 に対するラベル群条件と strict occupied budget を供給する。共有橋等は法線・核条件を同じ原物理行列で照合し課金を一回とする。V24 W.2 は適用条件が一致した片側部分に限る。最新残存域で一般 G9 の全条件を供給したわけではなく、元の実接行列の hzero、無条件 GridSpan、公式切断は今回なし。既受理成果はそのまま固定。

### 最終消費の正確な不足

`RectangularH3.ThirdG9.grid_of_g9_weighted_literal2342` の残る実引数は、同じ `x y base extra order picks` に対する
`Function.Surjective (g9PhysicalZeroMatrix2342 x y base extra order picks).mulVec`。
これは原腕 `(tangentMatrix x y base)ᵀ.mulVec w = 0` と、全 `s` での実 cross 列 `g9WeightedFactor2342 x y (picks s) ⋅ extra (picks s).earlier` との対評価零が同時に成立したとき `w = 0` を返す必要がある。片側 pure-product の成功だけから、二軸へ分配される extra を含めたこの仮定は従わない。

V24 source SHA-256: `786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7`。継承 W.2 自体が最後に「一般の第三ギャップで数値仮定は自動でない」と明記する。後続 W.3–W.5 の固定 (25,47,75;608) は本担当の一般 G9 終端とは別。
