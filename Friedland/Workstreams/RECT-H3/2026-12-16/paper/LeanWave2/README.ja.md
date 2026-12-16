# 長方形 H3 の分割形式化

論文の固定入力は `406860f29b06ae98dba887dbedf753496ea0803d`。前段の 11 モジュールは変更していません。ここでは補題だけでなく、公式と同じ整数格子の結論を追加仮定なしで得た領域を区別します。

## 公式の格子結論を Lean で証明済み

- `BoundaryPlateau.lean`：上端 c=(a−1)(b−1) の全寸法、および厳密範囲で欠損 E=ab−R≤L の全寸法。`SliceOpen` と `SliceLift` は、すべての切片を同一の因子リストで同時に全階数にし、そこから実接空間を張る。
- `NodalPlateau.lean`：厳密範囲で欠損 E≤L+1 の全寸法。a=b も含む。新しい接触方向の独立性構成から、同一因子の実接空間を張る。
- `SliceBudget.lean`：R/c 以下の所有ラベル数を探索せず、t=min(a,⌊R/c⌋) の一回の判定で、この等個数切片法を適用できる全寸法を扱う。条件は (a−t)(b−t)+t≤R。H3 の全成立条件ではなく、この構成の十分条件。
- `ShortPlanes.lean`：a=4、b<c<L（すなわち c=b+1）の無限族。座標と 2 平面を使った明示的な解で、有限探索なし。
- `ShortEven.lean`：対角 c=L のうち、a または b が偶数の全許容寸法。複数の2行ブロックに分けるが、共通の因子での同時全射を証明してから実接空間を復元する。
- `SmallAtlas/BinarySmall.lean`：4≤a≤b≤6 の許容全 59 形式。38 個の臨界階数区間の最大点にだけ実接空間証明書を置き、残る21形式はその射影。GF(2) での右逆は整数のビット演算に詰めて各行を一括照合し、その正しさから Lean 内で本物の複素接空間と整数格子へ移す。外部 Python の成功を公理として採用しない。

## 形式化済み基盤と、まだ要る証明

- `ContactOpen`、`ContactPair`、`ContactColumns`、`ContactQuotient`、`ContactFlag`：複数の非零小行列式を同じ因子データで実現し、実際の対因子の接方向と積の同時全射を与える。MARKED/CROSS の高階数接触・微分条件と各領域への適用は残る。
- `PacketLimit`、`PacketRows`、`PacketTransfer`、`PacketTarget`、`PacketCharges`、`PacketSeparate`：実際の三腕からの交差行、普通行の同時使用、摂動から全階数への持ち上げを形式化。割当と残余ブロックの全射性は別途証明が必要。
- `ShortPlateau`：短い第三軸の臨界階数ジャンプ、有限種の上限、幅を伸ばす帰納法の算術部分。`ShortPlanes` 以外の実際の幾何学的延長は未完。
- `PlateauEndpoint` と `UpperAtlas`：上限付きの同一階数区間を最大点一個で証明する方法を検証。上側の有限表は 103,368 組に対して 69,199 個の階数最大点で足りる。これは計算対象数の比較で、69,199 個を Lean 検証したという意味ではない（`ATLAS-COUNTS.log`）。
- `NodalResidual.lean` の `exact_iff_needsNodalH3`：形式化済み領域を除いた残りへの厳密な同値。右辺の追加証明は必要であり、無条件の `H3Exact` は未完成。上端の等号は厳密 H3 とは別の証明済み分岐。

## 検証

Linux で Lean v4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。コアの直列検証は `STAGE.log`、追加補題は `ADDITIONS.log` と個別ログ、追加有限形式は `SmallAtlas/full.log`。以前の `Lean` と `LeanLowMemory` を同じ階層に置き、`python3 verify.py /path/to/mathlib`。キャッシュを利用し、ローカル依存を一度ずつ、単一ワーカーで順番に検証します。Lean の割当ガードと OS のピーク RSS は別です。ログはこの検証範囲についての実測で、残りの証明の使用メモリを保証しません。

`python3 -B replay_binary.py` は公表した点から右逆を再生成する任意の独立照合。通常のカーネルは Python の成否を証拠として使いません。容量節約のため `verify.py` は `materialize_binary.py` で38個の Lean 入力を一時領域に再生成し、`RECONSTRUCTED-SHA256SUMS` との一致を確認してから、生成された各右逆等式をカーネルで証明します。

`ODD-DIAGONAL-NOTE.md` は、対角の奇数同士を有限例外なしで扱うための紙面上の短い帰納法です。このノートの追加は、奇数同士まで Lean で証明したという意味ではありません。現段階の形式的な残余はその枝を除いていません。
