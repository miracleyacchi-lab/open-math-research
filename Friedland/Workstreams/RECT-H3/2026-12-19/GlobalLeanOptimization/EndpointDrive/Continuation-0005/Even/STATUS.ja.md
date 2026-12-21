# 第22版 V.10 「偶数所有数」の最短経路

ペンシル対の偶数所有数 t=2w は、P32がすでに消費した
`allBoundaryMatchingHit0702` の一般 Matching に還元できる。
偶数幅なら同じ w を全切片に使えばよい。奇数幅 c=2n+1 では
単独余りの u から `ab ≤ r + u L` を導き、m=min(w,u) とする。
`c*m≤2*n*w+u≤r`、`2*m≤a,b`、`ab≤r+mL` より既存 Gate。
これはP30/P31で t の奇数制約を削除した主張ではない。
3切片余りに対しても両候補の同じ費用条件を持つ限り
`uniform_of_even_pairs_and_remainder_0005` の s=3 として同様。

受理の核心は `EvenPencilAlreadyMatching0005` の3宣言。
よって偶数tに対する新たな物理ペンシル／単独切片合成は不要。
`NotAdopted/` の直接構成は未受理で、最初の型エラー記録を保存するが再走しない。
この包摂はP32から実領域を増分除外するものではない。
