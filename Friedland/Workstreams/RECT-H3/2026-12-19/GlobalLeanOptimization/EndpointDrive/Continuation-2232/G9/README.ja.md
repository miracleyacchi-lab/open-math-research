# 一般G9 22:32 — 固定された4枝の実残余を元座標で供給

旧21:23までの受理結果は再走していない。ここで「合格」は
`*.accepted` のソース・オブジェクト・厳格・独立・guardの
ハッシュを照合したものだけである。

- `ThirdG7FinitePairedSlots2018.g7_finite_paired_slots`（宣言の
  名前空間は `RectangularH3.ThirdG9`）: 元右補集合の有限ラベルごとに
  固定された有理式族を構成する。左残余が非零のとき同じ元の
  基底とstacked行列から非零対角係数を選び、右の物理残余を
  再構成する。古い係数全体は一つの環写像で保持。
- `ThirdG7FourResidualFamily2018.lean`:
  `g7_four_residual_extensions2018` が零・左だけ・右だけ・両側の
  全4枝を同じ物理stacked問題で供給。自由パラメータの総数は
  順に (m,m+l,m+r,(m+l)+k)。この結果は実残余を覆うが、
  元の中心成分やraw根基座標をまだ復元しない。
- `ThirdG7FixedCodeResidual2232.lean`,
  `g7_fixed_original_code_residual`: 同じ原配置で離散元コードの
  4つの実ピボットが非零なら、固定した一つの分母で双方の
  stackを実際に供給し、前項の有限4枝を適用する。
  両側共通残余幅 (d=\#I-p-q) で追加枠は (0,d,d,d+(d-1))。
  整数枠の数だけから次元や階数を推論しない。
- `ThirdG7LiteralPathRecursion2123.lean`,
  `g7_finite_literal_donor_layer`: 元のラベルの `castSucc` と
  `Fin.last` を使う正確な有限Sigma合成。親の古い物理行列を
  変更せず、新donorの成分を文字通り追加する。ただし具体的な
  次枝の実現可能性 `hnext` が必要。
- `ThirdG7PairedRawModel2232.lean` は both literal raw
  complement の2リフトを先に固定する定義の受理オブジェクト。
  実特化による読戻し定理の合格とは区別する。

次の幾何は `ThirdG7PairedRawLifts2018` と `ThirdG7CentrePairLifts2018`
で各原根基・中心係数を供給してから、`ThirdG7FullLiteralDonor2232`、
`ThirdG7ActualNextRoster2232` の実経路で `hnext` を供給する。
`ThirdG7AllOriginalRosters2232` は正ランク射影初期チャートから全ラベルを
開く実装候補で、どの段も旧ピボットと旧原ラベルを固定する。
上記とは別に、G8に渡すには各元donorブロックの真の射影次元不足と
同じ共有橋1回分の補正を全チャートで証明する必要がある。
最終の同じ原行列の
`hzero : Function.Surjective ((g9LiteralStarMatrix x y base extra order picks).map
(eval (fun _ => 0))).mulVec`
は未供給。新規無条件GridSpan、公式除外、既受理wingの再走はいずれも無し。

共有単一guard、MemAvailable≥4,450,000 KiB、普通strict
`lean -j1 -M3350 -DwarningAsError=true` 最大22秒、独立
`leanchecker -v` 最大17秒。不合格の診断ソース・ログは別に保存。

次元側でなお必要: 実際に選ばれたコードの zero/left/right/paired と
その **実** 左右ランク増分の対応を各prefixの証跡と一緒に渡す。
生成できない枝・余分な自由枠の枝を残したまま全コードの
`m c < n` を主張しない。各受信先について G8 の実ファイバーから
`hblock : ∀ b, loss b ≤ allowance b` および
`hmargin : (∑ b, allowance b) + bridge ≤ gap` を供給し、
その後 `donor_common_avoids_finite_charts` を消費する。

22:41 JSTでG9の検証ジョブは全停止。追加受理:
- `ThirdG7PairedRawLifts2018.lean` の
  `g7_raw_pair_model_read` / `g7_raw_pair_append` は、実の効果因子から
  原左右補集合をちょうど (u+v) 枠使って補い、旧点を一つの評価で
  保持したまま原raw左右因子を全成分復元。厳格4.621秒・独立3.772秒。
  以前の型推論停止は明示型の入力、目標の左右の方程式、読戻しを
  個別に与えて解消。
- `ThirdG7OriginalZeroTail2232.lean` の
  `g7_original_zero_tail_selectors` は選択時だけ現ラベルを0に置く。
  旧ラベル全体の実成分を変えず、対角・星条件を保持する証明。
  新ラベルの物理因子はこの零で置き換えない。

`ThirdG7CentrePairLifts2018` の1回目は必要な受理済み
`ThirdG7PhysicalCentreResidue1732` のimport不足（exit1）。
正しいimportを固定したソースを保存したがD8の終端検証を優先するため
再試行していない。次はこのcentre lift、全体の
`ThirdG7FullLiteralDonor2232`、実次donorの
`ThirdG7ActualNextRoster2232`、全ラベルの
`ThirdG7AllOriginalRosters2232` の順で未受理のみを検証する。
