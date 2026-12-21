# 01:34 継続 / 第三ギャップ・G9

基準：01:13 の G9 検証済み成果（SHA256SUMS `eefb7c5192a44f5cc121a976826d507b47924d4001fc7fbe2501c1175d4833b6`）。既合格の再走なし。厳格Lean `-j1 -M3350 -DwarningAsError=true` 22秒、独立カーネル17秒、共有 flock とメモリ床の既存制約を維持。今回の合格は各 `.accepted` と `acceptance.tsv` に明示。ソースのみ、エラー、共有ロック待ち終了は合格ではない。

## 今回の直接接続

- V24 W.2 の単一左群近傍条件を、元のG7対角・選択星の**普通辺**について実際に証明した。各辺は右ラベル・左ラベルの原対。両方向の各星も対角も等価に読戻す。共有橋はこのグラフに入れていない。
- 非零階数 pivot の有限化は、実行列が全行階数のとき同じ実行列の列埋込みの小行列式非零を選ぶ。任意の right-neighbour row-count から全行階数を仮定するものではない。
- 原ラベルの各右近傍で、元の (M^{\mathsf T}X_i) に対する接頭の greedy 増加点だけが独立である。型検査結果や独立検証は個別 receipt 参照。全標点を覆う rank stratum chart、実 slot-count、全体 projector は連鎖の同一性が確定した部分だけ採用する。
- 二側 G8 の経路では原 rank pivot と star 方程式から物理旧prefixの (RL=0) を形成し、二つの実 span の階数和を pivot の階数で押さえる。旧ランクと現在選択ラベルの gain legality を同じ原配置で結ぶ。原 guarded ledger の raw loss（gain 0 の (2r-p-q), gain 1 の (r), gain 2 の (p+q+1)）を商の実階数から読む。これを実 fibre 順序と同一課金 DP に接続する。全体の strict margin を計算したとはしない。

## 未供給の終端

普通辺で得られる V24 W.2 十分条件のために、原受信先別の実辺・標点を同じ raw 環に載せ、全正階数 (k) の実 (T_k\ge k(A+B-k)) を対応範囲で証明する必要がある。W.2 の結語通り一般第三ギャップ全域で自動成立とは言えない。特に混合橋の列は二つの受信成分の和で、普通辺の直積条件を二重に数えない。代わりに二側 G8 の各 rank-stratum の同一占有 chart の原 slot 予算と共有部分の一回限り差を証明する必要がある。

`RectangularH3.ThirdG9.grid_of_g9_weighted_literal2342` に未供給なのは同じ原 `x y base extra order picks` での `Function.Surjective (g9PhysicalZeroMatrix2342 x y base extra order picks).mulVec`。原腕と共有extraの全対評価が零なら (w=0) の実 annihilator であり、別座標の一般非零性からは従わない。今回の無条件 GridSpan、公式カット、Git push はなし。

### 再開順位

1. `ThirdG8ActualCaps0134.lean` は原星からの (RL=0) と二側 prefix rank cap を分離し、`actual_g8_dp_caps0134` の旧段・選択次段を実際の pivot で供給する。以前の rewrite エラーは `g8-caps-attempt*.log`。元ソースは span を展開した等式と `g7OriginalCentreSpan` の表記を取り直すよう更新。
2. 実 charge 型と実 fibre 順を `ThirdG8ActualGuardedBook0134.lean` で結ぶ。 `ThirdG8ActualProjection0134.lean` の結論が使う残存入力は、普通辺の `r*(card I+card J−r)−1 < ∑ (real fibre DP)`。
3. `ThirdG8ActualFlatMargin0134.lean` のソースは実部分星の (2m\le r+1) という高階数部分を閉じる候補。普通辺合計が (AB) を供給した場合にだけ共通の strict margin に使用する。低階数の混合橋を除外したとは主張しない。
4. `ThirdW2ActualG7RightRank0134.lean` の初回 Strict は行の一次独立性に標準3公理を表示したが、最終型で二つの Fintype instance の `card` が一致せず、モジュール全体は未合格。診断は `actual-g7-rank-attempt1.log`。既合格の有限 minor はこの結論の全行階数が供給された後だけ使う。

01:48 JST 最終：独立合格は3モジュール（実G7辺・近傍の単一群、実右pivot有限被覆、実G8旧/選択後ランク上限）。修正した guarded charge の最終試験は共有ロック待ちの終了コード75で、Leanを起動していない。変更後の charge 源は未検証であり、保存した前回の Strict エラーと混同しない。全体の最短経路は NEXT.txt 参照。
