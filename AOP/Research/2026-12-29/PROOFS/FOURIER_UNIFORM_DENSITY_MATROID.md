# Fourier残余の正確な座標matroidの均等配分

これは実rankの完全証明ではなく、rank Dの一接空間証明と対称性が得られた場合の算術的な完全配分定理。ベースごとの物理局在化という追加義務を残す。

前のFOURIER_RESIDUAL_INVARIANT.mdのRを考える。標数0で一般射影tangentの行座標matroidはrank D。有限個の行部分集合ごとのgeneric rankを、共通の物理pointの非零minor opensの積により一つのmaximal matroidとして扱う。Binaryでは(物理σ,Fourier v̄)基底でT_KとD_kerLのmonomial作用が推移的。TernaryではU=P·DFTが4sectorを循環するので、初sector基底をU,U²,U³で他sectorへ移した座標基底を使う。U⁴=Idであり、UはT_kerHとD_kerLのWeyl作用を相互に共役するため、それらは移した各基底でもmonomialである。こうしてS本の座標線に推移的な群が得られる。一般rank matroidの構造もこの群で保たれる（群は物理Segre cone automorphismなので一般pointを一般pointに移す）。

任意rank-Dのbase Iを一つ固定し、座標線上の置換群像（有限）からその移動を平均する。各subset Aについて、移動baseとAの交わりはいずれも独立だから `rk(A) ≥ E_g |gI∩A|= D|A|/S`。よって座標matroidは均等密度。

r=floor(S/D)に対して
```
|E \ A| = S−|A| ≥ r (D−rk(A)).
```
これはmatroid base packing theoremの仮定。従ってr個の互いに素なD-element basesが存在。またs=ceil(S/D)に対し|A|≤s rk(A)だからmatroid partition theoremにより全座標集合をs個の独立集合に分割できる。**整数丸めだけは完全に解消できる。**

しかし座標の部分集合上で一つの射影tangentが独立とは、他座標を0にできることではない。異なるbaseを任意の物理prototypeに割り当てるだけでは親の複数tangentが独立にならず、detの相殺や共通行依存を除いていない。必要な次の一様補題はこの配分の少なくとも一つを物理局在化（tropical勝者や真のSchur residualなど）へ結ぶこと。上のrank-D matroidが一般であってもAOP非欠損が自動的に従うわけではない。Ternaryの移したbasisでは最初の単入力Fourier座標のmonomial展開と同じとは限らず、局在化に際してbasis変換も正確に使う。

39因子の残余ではS=4·3^31,D=79、S modD=78であるからceilは余裕1。この均等配分は最後の丸めの算術が障害でなく実全接空間の幾何が障害であることを示す。39因子の全critical frontierは未証明。matroid packing/partitionは標準既知定理（Edmonds 1965）を使う；新規性主張なし。
