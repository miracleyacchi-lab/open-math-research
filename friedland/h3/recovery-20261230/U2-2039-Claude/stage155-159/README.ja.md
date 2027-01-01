# 元の U2 に対する a ≥ 37 の完全証明

Lean 4.33.1 で各ファイルの厳格コンパイルと leanchecker が成功した。closed37 と target159 の公理は propext、Classical.choice、Quot.sound のみ。

* U2G155 の back155 で、格子点集合の外で消える解を検査式に射影する。
* U2G156 の direct156 で印のない点に格子点集合の補集合の座標ベクトルを一つずつ割り当て、元の二重和の式で補集合の係数が全て消えることを導く。hit156 は素数 2、m=0、p=T と整数係数による既存の effectiveFloorRawPeriodHit560185。追加のランク仮定はない。
* U2Table157 の rows157 で a=37, 37≤b≤56, 0≤d≤3b−L の場合を全数検査する。U2G158 の select158 が格子構成等で覆えたものを除き、8形式を残す。ここで L=a+b−2, E=ab−expected, d=E−L。
* U2Hits157 の5形式は前段の行列証明書を使い、元の第12の否定条件に矛盾する。U2Cuts157 の3形式は Bank29.by89 と V24U2.cut による。数値表で選定した「候補数」を網羅性の根拠にしていない。
* U2Stage159 の closed37 は元の after1267 S に 37≤a を付けた入力の無条件証明。target159 は元の U2 全体と rest142、finite159 に限った同じ二入力の連言の同値。finite159 は a≤36。U2 全体の証明はまだない。

再生には stage151-154 までの環境と依存を復元し、bash replay.sh を実行する。
