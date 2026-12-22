# 有限7葉の真右端境界を階数の整数区間に変換（0534）
旧P32の95切断と非空rank windowは固定。任意の自然数a,b,r,dに対し、4≤a≤b、r<ab、d≤Upper(a,b)−1なら
`d ≤ smallRankHigh0225 a b r ↔ expected a b d ≤ r`。
証明は E=ab−r>0 と Nat除算・ceilDiv の正確な不等式、ab=r+E を使う。個別点判定ではない。
a≥13の三箱について、下端は `R0=expected a b (L+5)`。
centered/upper は `c+6≤2L ↔ r<expected a b (2L−5)`、
braid/projective は `c≤L+b ↔ r<expected a b (L+b+1)`。
`3b<ab−r ↔ r<(a−3)b` と併用するため、各軸組のランク候補は [R0,(a−3)b−1] に限る。
これは初めから旧条件に含まれていた範囲の正確な再表示で、新cutではない。
外部集計（軸組だけ走査し区間の長さを加算、Lean受理件数やliveの個数ではない）：
A axis pairs 558 crude rank range 419956 exact interval candidates 133369 difference 286587
B axis pairs 2484 crude rank range 8815046 exact interval candidates 3640071 difference 5174975
C axis pairs 327888 crude rank range 94536950354 exact interval candidates 39876755413 difference 54660194941
上記差は粗いrank範囲に対する除外候補数。旧P32の真の公式残域の増減に換算しない。
必要な非空rank窓、実祖先切断否定、実幾何は別途残る。

## wide G9 の実P32残域
`p32_rank_top_g9_gap_remainder_zero0534` は実P32 Scopeを直接入力し、Strict、真右端、L≤c、6≤t、2t+1≤a、E=t(L−t+1) の下で
`(expected a b c - c) % (t-1) = 0` を返す。既存wide三cut（even/odd/mixed）を実際に消費した必要条件。非零余剰なら全ドナー数・u,qの条件を真右端の商不等式から供給できる。狭幅・小t・gap不一致・零剰余は未解決。他の領域の全称GridSpanを意味しない。
