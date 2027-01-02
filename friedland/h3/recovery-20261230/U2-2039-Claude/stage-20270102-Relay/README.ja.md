# Friedland 長方形 H3 の U2　式（73）の同時実現と有限表の更新

2027年1月2日。Lean 4.33.1。共通名前空間は RectangularH3.U2Jan。

**研究用の `claudeU2Closed` の無条件証明は未完成です。** この版で第24稿の低側にある複数の無限族を直接証明しました。確認の入口は `work/U2Endpoints73.lean` の `Next.covered` と `work/U2Next.lean` の3つの同値定理です。公理の検査は同名の .log、独立の再検査は .check を参照してください。

## 今回証明できた集合

L = a+b−2、c = L+t、R = ⌈abc/(L+c)⌉、m = ⌊R/a⌋、D = 2m−b とします。`Boundary.Core a b t` は次の全条件です。

- 5 ≤ a ≤ 8、2001 ≤ b、5 ≤ t、t+6 ≤ L。
- 19226 ≤ b なら b < 4t+540。
- b ≤ 19225、t < 610、D < 260 の3条件は同時には成立しない。

この Core に 100t ≤ 43b を加えたとき、次のいずれかなら `GridSpan a b c (expected a b c)` が成り立ちます。期待階数の式との一致は `LowLayout.expect` です。

| 範囲 | 主要定理 |
|---|---|
| a=7 または 8 | U2LowTests の LowLayout.grid78 |
| a=5 かつ 5 が R を割る | U2LowDiv の Shifted.five |
| a=6 かつ 3 が R を割る | U2LowDiv の Shifted.six |
| ある整数 0 ≤ δ ≤ D+2 で Shifted.PairOK a b t δ が成立 | U2ShiftRealization の Shifted.pair_grid |

いずれにも未証明の幾何学的仮定はありません。例えば `Next.low_witness` は以前の残余例 (7,20000,26673) の所属と GridSpan の両方を証明します。`Shifted.change_works` は (6,2001,2679) で調整前の本数判定が失敗しても、調整によって GridSpan を得る例です。

## 幾何側の証明経路

1. 第24稿 §8.44–8.48 の式（73）を使います。U2Relay73 で隣接した床関数の増分を一つにまとめ、共有次元同士の差が高々1であることを証明しました。U2LowAnchor では星のない場合にも §8.45 に合わせて 1 と dᵢ−1 に分けます。
2. U2RelayMap、U2RelaySolve、U2RelayWide で隣接2群の張る空間を扱います。U2RegularRelation、U2RowChart、U2RelaySeparate の多項式変形により、関係行列に関する射影条件 Anchor と受け手別の補間条件 Local を別々の配置で証明できます。最後に `Relay.Plan.separated` で一つの配置を得ます。
3. U2AnchorMatch、U2AnchorCut、U2CutSize、U2CutPair、U2CutLarge では Hall の定理の条件を群の部分集合に移しました。3群以上を含む場合は本数の上界を使い、2群のうち相互に向く場合だけを算術条件に残しました。7群と8群では相互に向く組はありません。
4. U2Feed、U2Seats、U2SeatsFull は通常列と星の列の値を同時に実現します。U2Bins、U2MakeSide、U2Counts73、U2Marks、U2Ordinary、U2Arrangement はその添字と容量を構成します。U2LowTests の `tests` により第24稿の局所計算を `short191 = ⊤` まで接続しました。この定理は a=5,6 も含みます。
5. U2Phase では配分表の全ての Cᵢ に同じ δ を足すと両辺に同じ量が加わることを使い、容量評価を保ちます。U2PhaseCycle は a が ρR を割ると表の値が ρ 周期になることを示し、U2LowDiv は ρ=1,2 の場合に必要な調整値を構成します。これらの調整と Hall による射影の構成は今回加えた証明手法です。
6. 第24稿の補題8.10に対応する `Repeat.lemma810` と `lemma810_exists` は U2Lemma810 に収録しています。高側の各局所条件 `High86` から最終的な同時実現に至る一般の証明は残っています。

## 有限表

`CertificateScope.finite` の全56,018行と `RankTable.whole` の対応を使います。以前の61行に、新規の二進計算25行と拡大体を二進展開する計算6行を加えました。U2TriangleTest、U2TrimInit、U2TrimProof では、指定された行を順に選択し、各ピボットの検査後に消去済みの行を捨てる計算の健全性を証明しました。U2TrimSplit は長い計算を分割し、U2TrimBridge は結果を複素数上の GridSpan に移します。外部の行選択や探索の正しさを仮定しません。

- `Advance.all_certified` は相異なる92行の所属と Radial、リスト外55,926行という個数を証明します。92行は cases.csv にあります。各行の GridSpan は `Advance.proved` です。
- `Advance.small` は有限表中の abc ≤ 1874 の全ての行を覆います。`Advance.minVol` と `first_unlisted` は残る最小体積が 1875 で、(5,15,25) が `Narrow.Left` にも属することを証明します。
- `Next.finite_iff` の右辺には `Narrow.Left` が加わります。55,926はこの絞り込みの前の件数です。元の U2 の未証明件数を表す数ではありません。

## 残る証明と公式提出

`Next.central_iff` は任意の追加領域 P について、従来の中央域を低側の Middle と Outer のうち `Next.Unpaid` を満たす場合、および高側 Outer の High に還元します。低側では a=5 で 5 が R を割らない場合と a=6 で 3 が R を割らない場合のうち、どの δ でも今回の相互本数条件を満たさないものが残ります。

`Next.five_endpoint` と `Next.six_endpoint` は (5,2001,2671)、(6,2001,2672) がそれぞれ中央上端の条件、Outer、Low、Unpaid を満たすことを示します。U2Survive は両方で 0 から 287 の全ての調整値を Lean カーネルで検査しました。この失敗は今回の十分条件に限られます。いずれも GridSpan への反例を示していません。これらの具体例で有効な相互関係の共有方法を与えることが次の課題です。

有限表、`Next.short_iff` の中央有限域、上記の中央域の残余が未完です。旧経路の `base/lean/U2Envelope.lean` の originalOfTables と `base/lean/U2Consolidated.lean` の original18 は対応を記した参照ソースです。この版では旧経路全体の再コンパイルと最終名への接続を完了していません。無条件の最終定理に見せる宣言は作っていません。

[公式 PR #434963](https://github.com/lefttosolve2/open-math-agents/pull/434963) は4枝への分割と H1 の証明です。今回の追加分は研究用で、未証明の枝を解決済みとして提出していません。公式の残る H2、H3、H4 と研究用の residual の範囲は previous/submission.md に区別して記載しています。提出済みファイルは submit/receipt.json で識別します。

## 検証と出典

- 第24稿の原文は base/reference/Friedland-V24.tex。SHA-256 は 786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7 です。[直前の保存版](https://github.com/miracleyacchi-lab/open-math-research/commit/580ed0322f08cbae07ba50e46c631a4a38ac8a3c) の351モジュールのソースは保持しました。
- modules.txt は今回の作業用 Lean モジュール458件の依存順です。既存351件と今回追加の107件が含まれます。各モジュールを警告エラー化とカーネル検査を有効にしてコンパイルし、個別に leanchecker で検査しています。U2Next.log に集めた18定理では propext、Classical.choice、Quot.sound 以外の依存公理はありません。
- 展開先で `sha256sum -c --quiet SHA256SUMS` と `python3 packcontinuecheck.py` を実行すると台帳、検査記録、提出原本との一致を確認できます。Python の検査は Lean の証明の代用にはしていません。
- 完全版 ZIP には .olean を含みます。GitHub の Source.zip はソースと検査記録の保存版です。Lean ランタイムと Mathlib 配布物は別途必要です。hashes と previous/submission.md の配置に従い、既存の実行環境では `bash verifyU2.sh replay`、復元からの再ビルドでは作業用コピー上で `bash verifyU2.sh restore` を使います。
