# 第240～242段　余裕ゼロを含む中央域

r=expected a b c、E=ab−r、m=⌊r/a⌋、D=⌊2r/a⌋−b、H=c−⌊2r/a⌋ とする。5≤a≤8、38≤D、24(D+1)≤m、D+7≤H、3H≤m なら、元の U2 は追加仮定なしで成り立つ（closed242）。integer242 は r+E=ab と cE≤rL を使って直接 GridSpan を導く。従前の aD の余裕が全くない cE=rL の場合も含む。perfect242 は (5,2508,2619,6402) での具体例。

Data.plan と Data.cell は整数配分から全ての列、星点、受け手の数値条件を構成する。full242 は元の U2 を、この領域を外した中央側と第一辺の有限側の二つに戻す同値。全域の証明は未完。
Lean 4.33.1 厳格コンパイル、leanchecker、主要定理の公理検査を実施した。依存を復元して bash replay.sh で再検査できる。
