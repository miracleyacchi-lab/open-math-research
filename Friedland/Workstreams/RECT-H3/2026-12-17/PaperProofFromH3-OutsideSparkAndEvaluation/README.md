# 長方形H3：外ラベルの全小行列と実切断の評価

固定親 `a9117c31c43dc426fd3c19d7bb17b73efe74d38b`。
[前回の接触・切断の形式化](../PaperProofFromH3-CutsAndMotion/README.md)と、
FOURIER全分岐の証明を再利用する。公式長方形H3の完成・提出ではない。

## 外ラベルの係数行列

[ActualOutsideSpark134](Contact/ActualOutsideSpark134.lean)：
一つの実標点配置と同じ多項式の接関係・余法線で、外ラベルに許される係数を実際の
多項式接行列から構成する。選択条件 (H+\rho\le k) のもとで、どの (\rho)
外ラベルを取っても非零小行列式を持つ係数行列を得る。
単なる一組の列独立性ではなく、選択ラベルを固定した有限置換を元の多項式関係
に施して同一の開集合に揃える。

## 相関した切断と実評価

[切断の正規化](Cuts/FortyEightNormalizeCut134.lean)、
[切断後の実評価](Cuts/FortyEightCorrelatedEval134.lean)、
[幅が不揃いな親空間での積の階数](Cuts/FortyEightWideRank134.lean)。
切断ごとのピボット表示を仮定せず、任意の実際の切断空間から作る。
親リストの幅が違っても、選んだ共通幅部分の切断で失うピボットは、
元の親空間での真の余次元以下。評価の座標の代数的独立性、親リストの
同時位置は、紙面の幾何から供給する入力である。

## 再現

各 .lean と同名の厳格ビルド・独立カーネル再生ログを保存した。旧パケットは上書きしない。
固定 Lean 4.33.1 と指定 Mathlib で、依存を import 順に読み、
`lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean`、
`leanchecker -v MODULE` を使う。Draft に置くソースは未検証であり提出に入れない。

## 実際の移動補正から比較式へ

[ActualOutsideJet134](Contact/ActualOutsideJet134.lean) は、外ラベルの第二軸を動かしたとき、同じ標点の多項式関係を微分して、本来の接方向の商で成立する等式を与える。
[ActualOutsideCost134](Contact/ActualOutsideCost134.lean) は、その等式から実際の外ラベルの係数に伴う階数費用の上界を出す。ここで検証したのは単方向ずつ選ぶ分岐で、全平面を含めた混合選択を閉じたものではない。

[Cuts](Cuts/) の FortyEightSampleAverage134 は、同じ所有列の切断後の実評価と厳密な支持ラベルの欠落を使い、点ごとの任意の階数下界を仮定せず \(T_*\) の平均評価を導く。実所有点の配置が合同の親形式・代数的独立な評価座標の条件に合うことは別。

## 他分岐

- [NEAR12](SmallWide/)：純粋分割の成立する紙面の数値条件を、実際の一つの配色・二つの供給元・同じ標点を使う GridSpan へ接続。残るのは全対象寸法で条件のいずれかを満たすという被覆。
- [SIX_ONE](FirstAxes/)：実行列の巡回への移し替えと、分割境界の短/短・短/長における多項式の核の次元上界。実評価の核をそこへ渡す工程は別。
- [PROJECTIVE](Projective/)：実際の支持速度の階数 \(q_P+cp=\nu+rw\)、非満支持における真のヤコビアン像への持ち上げ。接触旗の変分をすべて導くものではない。
- [奇数対角](Early/)：3次元所有ブロックの実商、固定所有での局所 \(W,H_i\) の階数、外部の腕との対応。共通配置での全体階数は別。

### Verified arithmetic exit for FORTYEIGHT
All 938 mixed rate rows (834 mixed and 104 mixedL) pass strict Lean and independent kernel replay, including the aggregate dispatch in `FortyEightAllMixedRows134`. This closes their rational arithmetic, not the hypotheses `BoxGrowthInput` and actual normalized geometric bounds. The worst strict run for the numerical chunks used 2,866,880 KiB peak RSS. `FortyEightEvalToCode134` proves the surviving-evaluation to column-code transfer with explicit agreement of the column generators.

### Balanced code connection
`FortyEightFrameSupport134` proves the existence of an actual word with the joint support of the subcode. `FortyEightTightNecessary134` uses it to derive the mixed necessary inequality when an actual balanced unit-tight frame and the correlated-sample configuration are supplied. The existence of such a frame on the same actual geometric configuration is not proved here.
