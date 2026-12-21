# G9/G2・固定双線形形式の根基層 (1159)

対象は原 `star-boundary-routing/PROOF.md` §2 の同一4行である。
旧 `ThirdG9G2FourVariation1139`（ハッシュ固定）をそのまま消費する。
各 module は共有ロック、MemAvailable ≥4,450,000 KiB のもとで
Lean 4.33.1 `-j1 -M3350 -DwarningAsError=true`、独立 `leanchecker -v`
を使う。標準3公理以外の監査結果は認めない。

- 右根基かつ非左根基: 元4行と右根基条件の連立は
  `g2RightRadicalConstraints F x₂ (y,z)=0` に厳密に等しい。
  この写像は `F x₂ g ≠ 0` を満たす実 (g) の下で
  `range F.flip × K` へ全射。
- 左根基かつ非右根基: 元4行と左根基条件の連立は
  `g2LeftRadicalConstraints F y ((x₀,x₁),x₂)=0` に厳密に等しい。
  `F e y ≠ 0` の下で `(K × K) × range F` へ全射。
- 両根基: 何を検証したかは Verified の receipt による。写像目標は
  `range F × range F.flip`、両方の根基条件下で元4行は零。

いずれも固定双線形形式の実係数読戻しであり、実際の全ラベル配置に
対する階数層の次元・射影、G8との合成、一般G9の無条件GridSpan、
公式残存領域からの除外ではない。右のみ根基でランク2の固定形では
余次元が3となり、四条件が独立と称してはいけない。
`Attempted` は未受理の診断であり、依存として使用しない。

## 受理した宣言と原ログ

共通の前提: `{K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
[AddCommGroup Y] [Module K Y]`。名前空間は全て `RectangularH3.ThirdG9`。
`Verified/*.lean` の各定理本文の前に完全な型がある。

|モジュール|厳格 Lean (秒 / KiB)|独立 kernel (秒 / KiB)|
|---|---:|---:|
|ThirdG9G2RightRadical1159|2.855 / 1,899,020|3.185 / 1,619,768|
|ThirdG9G2LeftRadical1159|2.445 / 1,901,120|3.125 / 1,619,776|
|ThirdG9G2BothRadical1159|2.899 / 1,897,948|3.102 / 1,619,936|
|ThirdG9G2RightRadicalRank1159|3.185 / 2,291,468|2.978 / 1,977,688|

`Verified/*.accepted` にソース・olean・strict/kernel・guard ハッシュを保存。
`Replay/` のスクリプトにルート作業パスを渡す。必要なら
`G9_VARIATION_DIR` を、固定済み `ThirdG9G2FourVariation1139.olean` を含む
ディレクトリに設定する。マニフェストがそろう受理済みモジュールは
照合のみで終了し、再検証しない。

## 一般G9の残り

原稿の受信先 (S)（所有 (s)）について (A=a-s, B=b-s, N=R-s)。
全ての同一 raw 標点で決まる普通行と、同じ二標点を共有する
`g2FourRows` から、ランク (r>0) の射影 incidence を排除する
幾何が残る。原G2の評価は
[
 -(A-r)(B-r)-1+
 sum_ell min(e_ell,delta_{t_ell}(r))+
 (2-min(r-1,2)).
]
ここで最後の項は固定形の4本が常に独立と仮定してはならない理由。
G8のグラフ損失評価を実際の外部群と結ぶこと、有限個の rank-open
の同一点での実現（全受信先）、元二軸配置の実接行列への輸送が必要。
局所証明の次元計算を一般G9の物理階数・公式cutとして数えない。

## 右根基の正確な rank

`RectangularH3.ThirdG9.g2_right_radical_range_finrank` は
有限・自由な `range F.flip` に対し、`F x₂ g ≠ 0` の下で
`finrank K (range (g2RightRadicalConstraints F x₂)) =
finrank K (range F.flip) + 1` を与える。
さらに `g2_right_radical_flip_range_finrank_eq` が、有限な (Y)
では `range F.flip` と `range F` が同じ rank であると保証する。
重い商同型の特殊化による既定 heartbeat 停止は、range 等式と
`finrank_prod` の直接書換えに置換。制限変更なし。
