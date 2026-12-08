# 二つの非零 residue receiver — 最終 hash 独立レビュー

2026-12-08 JST。担当: literature agent。作者の最終 hash 指定後に全文を read-only で確認。追加 parameter test は実施していない。

## 1. 対象と結論

- 原稿: `../residue_receiver_continuation/RESIDUE_RECEIVER_PROOF.md`
- SHA-256: `6f09cec363c1556b099e182d557ace32d3ba89ba25745359721b18f9122b66a8`
- Anchor dependency: `4980ecaefc422d41b8d68720ce5dbc44237942cf05720748a7e991fd014c8ce1`
- Pooling/growth dependency: `9d0a81d1360dc2787af75d9df7e344176224a5fc011c37264d91cffcf3504854`

**判定: Theorem R は、記載された全範囲・全 E について、凍結済みの actual local inputs と原稿の一様合成から正しく従う。数学的 gap は見つからなかった。**

具体的な範囲は

\[
s\in\{1,2\},\quad n\ge2,\quad t=3n+s,
\quad b,c\ge2n+s+2,
\]

\[
f_3(b,c,t,E)=[3bc-t(b+c+1)-3E]_+
\quad\text{for all integers }E\ge0.
\]

小さい幅や n=1 を含めてはいない。原 Friedland 予想全体の証明、世界的な初出、Lean の幾何 formalization、official acceptance を本レビューで認証していない。

## 2. 定義と local inputs

原稿 §1 の実際の span は t 個の full tangent と E 個の A-only arms で、AOP の predicate `T(2,b−1,c−1;t;E,0,0)` に一致する。full tangent の affine dimension は `b+c+1`、probe は3。dimension-count 下界の向きは正しい。

Anchor の all-E statement、three-C2 pooling の exact common-pair statement、C3 packet の true AOP leaves はそれぞれ別の final-hash review で確認済み。54 anchor shapes の指定144 minors、12 growth shapes、2 pooling bases を実際の因子から独立再計算した記録を併せて保持する。

§2F の free C3 の直接証明も確認した。B3 に C-only `3+s` と A-only `6−s` を置く葉は、既知の `T(2,2,2;0;0,4,5)` の permutation。残る B1 の `n−1` 本を三 C-only pairs、`b−n−2` 本を三 A-only probes で埋める。総数が t と `3b−t` に一致する。この証明の完全な独立定式化は `C3_AND_FREE_C3_AOP_PROOF.md` にある。今回必要な free input はこの短い証明で満たせる。

## 3. 全ての C-width を覆う分割

`c_A∈{s+2,s+3,s+4}` のうち `c_A≡c mod3` を満たすものは厳密に一つ。`L=c_A+3(n−1)` とすれば q=(c−L)/3 は整数。

q≥0 の場合は `a2=0,a3=n−1,F=q`。q<0 の場合は `a2=L−c=−3q,a3=n−1−a2,F=0`。後者について

\[
0<a_2\le(s+4)+3n-3-(2n+s+2)=n-1.
\]

よって全 counts は非負整数で、a2 は3の倍数。C-width と own-label counts は

\[
c=c_A+2a_2+3a_3+3F,
\quad\tau+3(a_2+a_3)=t.
\]

C2 が存在すれば a2≥3 なので n≥4。従って pooling の n≥3 条件を落としていない。n=2,3 で pooling lemma を無理に適用する必要はない。c>t の場合も q≥0 の free C3 blocks を含む同じ式で処理される。

## 4. Literal conormal の直和

各 own z が一つの chosen C block に支持を持つため、その label の A/B arms はその block のみへ条件を課す。一方 C arm は自由な全 C を持ち、各 block の C-direction を独立に選べる。

その結果、各 block の own labels は full tangents、他 block の labels はその**同じ actual pair** の C-only arms として現れる。これは原 tensor space の実際の conormal equations の直和であり、任意の abstract normal matrices を導入していない。

pooled C6 内では三 C2 の cross equations が残るが、それらを Lemma P に含めている。その内部を不当に独立な C2 conormals に分解していない点も確認した。probe の C factor を各 anchor/C6/C3 block に支持させるため、probe は該当する局所 conormal のみに作用する。

## 5. 一つの global actual pair tuple による同時実現

固定するものは C patterns のみで、全 labels の A/B factors は自由変数。各 local system の own subset と complementary C-only subset は global list の異なる labels を全て一度ずつ見る。global space から local parameter space への射影は全射である。

従って各局所の非零 minor は同じ irreducible affine global parameter space へ非零のまま pull back される。有限個の minor polynomials の積は非零。private probe variables も自由に含めるため、同じ actual pair list と全局所 probes が同時に存在する。

有限 witness を作る際の B-support、conic A factors 等は、この global space 上に追加固定されていない。存在証明用の特殊化を、すべての局所で同時に満たすべき制約として誤用していない。

## 6. Dimension sum と端数処理

C-width cJ、own-label count kJ の block の signed conormal は

\[
D_J=3bc_J-k_J(b+c_J+1)-(t-k_J)c_J
=c_J(3b-t)-k_J(b+1).
\]

Anchor、pooled C6、ordinary C3、free C3 の記載式はすべてこれに一致する。幅と labels の総和により

\[
D_A+(a_2/3)D_P+a_3D_T+FD_F
=c(3b-t)-t(b+1)=3bc-t(b+c+1).
\]

各項は当該範囲で正。Anchor の最小値は `sn+(s+1)(s+3)`。他の各項は原稿の positive perfect probe counts の三倍である。

Anchor 以外の blocks は perfect であるため、その probes を先に置き、anchor の probes を最後に置けば、唯一の D mod3 の端数は anchor に残る。anchor の floor/ceil の双方は同じ finite configuration の別々の非零 minors で確認され、成長でも維持されている。従って all-E formula への移行に独立性の未証明な仮定はない。

最後に fixed-C witness の期待 rank は、generic unrestricted triples/probes に対する rank-open を与える。全ての configurations に対する dimension-count 上界と合わせて generic equality が従う。

## 7. 原 critical square での local 適用範囲

§7 を記号的に独立確認した。`9≤a≤m`, `r=ceil(am²/(a+2m−2))`, `H=m²−r`, `h=m−1`, `t*=ceil(3H/(2h))`。

- `r≥ceil((10m−1)/3)`：m≥10 では a の単調性と `7m²−68m+7>0`、m=9 は r=30。
- `r<(m²+2m)/3`：a≤m から `r<m³/(3m−2)+1`、差 `4m(m−1)/(3(3m−2))>1`。
- 従って `t*>m≥9`。
- 下界 r を代入すると `t*≤ceil(3m/2−7/2−3/(m−1))`。
- m=2k で `t*≤3k−3`、m=2k+1 で `t*≤3k−2`。t*=3n+s の s=1,2 なら n≥3 と `m≥2n+s+2` が従う。s=0 には旧 theorem の `m≥2n` が十分。

これらの上下界は r>t* も与える。よって E=r−t* は非負で、local formula は

\[
f_3(m,m,t_*,r-t_*)=[3H-2ht_*]_+=0
\]

となる。これは単独の triple receiver の飽和を証明する。複数の first-factor groups に distinct own labels を割り当てる budget、または corank recovery の証明までを含むものではない。原稿はその global obligation を §7 末尾で明示しており、local result を原予想の全証明に読み替えていない。

## 8. 確認限界

本レビューは凍結された実証明書と記号的構成の数学監査である。新しい数値範囲の試行、全既存文献の網羅、全 archive の数学的再証明、formal theorem prover による geometry の verification は行っていない。主張の parameter 範囲とそれ以外の未処理 obligations は区別して保持する。
