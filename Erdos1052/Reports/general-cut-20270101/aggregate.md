# 供給行の集合をまとめて評価する不等式

2027-01-01 JST。前稿で置いた $\log(K+2)\le H$ を使わない。高い指数があるという理由だけでは、少数の小さい底が多数の行を支えられるとは限らない。一般の核での供給の内訳に直接適用する。

## 1　設定

$L=\log\log X,\ \eta=1/\sqrt{\log L},\ H=\exp(\eta\log X\log\log L/(500\log L))$ とする。X は十分に大きい。自然対数を用いる。$\eta\to0$、H は任意の固定冪の $\log X$ より速く増加する。

任意の素数冪 $p_i^{e_i}$ の有限族 I を取り、$p_i^{e_i}+1$ の異なる奇素因数の個数を $r_i$ とする。$[X,2X)$ の素数のうち少なくとも一行を割るものの個数を $V(I)$ とする。$S(I)=\sum_{i\in I}\log p_i$、$D(I)=\sum_{i\in I}(1+\log_2(r_i+2))$ と書く。

**定理。** 一様な絶対定数で
$$
 V(I)\ll \frac{X}{(\log X)L^7}
 +\frac{X^{2\eta/3}}{\log X} S(I)
 +\frac{X}{H^3}D(I). \tag{1}
$$
完全性も指数上限も仮定していない。したがって特に、$V(I)\ge X/((\log X)L^3)$ なら
$$
 \boxed{\frac{S(I)}{X^{1-\eta}}+\frac{D(I)}{H^2}>1} . \tag{2}
$$
実際、左辺が 1 以下なら (1) の後二項とも第一項より小さい。

## 2　証明

$e_i=2^j u$、u 奇数。各 $d\mid u$ に対し [Zsigmondy](https://mathworld.wolfram.com/ZsigmondyTheorem.html) を $p_i^{2^{j+1}d}-1$ に適用する。対応する原始素因数は $p_i^{e_i}+1$ を割り、位数で区別される。指数 2 の例外と底 2、指数 6 の例外を両方差し引いても $2^{\omega(u)}\le\tau(u)\le r_i+2$。従って $2e_i$ の素因数を寄せ集めた集合 P は $|P|\le D(I)$。

対象素数 q についてある i で $d=\operatorname{ord}_q p_i$ が $2e_i$ と $q-1$ を割る。$d\le X^{\eta/3}$ の場合、各 d で $p_i^d-1$ の素因数の積を比較して合計は (1) の第二項以内。$Y=H^3$ とする。$Y$ を超える P の元が $q-1$ を割れば、該当数は法ごとに高々 $2X/Y$ なので第三項以内。

残った q は Y 以下の素数からなる $q-1$ の約数 f を持ち、$X^{\eta/3}< f\le X^{\eta/3}Y\le\sqrt X$ となる。実際 d の素因数を一つずつ掛ければよい。$\delta=30\log L/(\eta\log X)$ とし、乗法関数 $g(1)=1,\ g(r^a)=r^{a\delta}-r^{(a-1)\delta}$ を用いる。$f^\delta>L^{10}$ かつ $f^\delta=\sum_{l\mid f}g(l)$。各 $l\le\sqrt X$ に Brun–Titchmarsh の上界 $O(X/(\varphi(l)\log X))$ を適用（l=1 は素数計数上界）して、残った個数は
$$
 \ll \frac X{L^{10}\log X}
 \prod_{r\le Y,\ r\ \mathrm{prime}}
 \left(1+\frac{r^\delta-1}{(r-1)(1-r^{-1+\delta})}\right).
$$
$\delta\log Y=0.18\log\log L$。積の対数は $\sum_{r\le Y}(\log r)/r\ll\log Y$ によって $O((\log L)^{0.18}\log\log L)=o(\log L)$。以上で (1) を得る。ここで Y を超える法を個別に数えたため、$\eta$ を 0 に近づけても定数は一様である。

## 3　一般の核の行列に接続

[matrix.md](matrix.md) の $w=(I-P)^{-1}(\log b_i)_i$ を使う。ここで P は供給割合の行列。残りの成分から選んだ親の集合 I に対し
$$
 \log p_i\le w_i/e_i,\qquad
 r_i=\omega(\operatorname{odd}(b_i))+\#\{j:C_{ij}>0\}.
$$
右辺第二式の等号は $b_i$ に残りの底が含まれないため。従って核の不足分のうち区間内で $v_q(B)>0$ の奇素数が N 個あり、それら全てを I が担当する必要があるとき、$N\ge X/((\log X)L^3)$ なら
$$
 \frac{\sum_{i\in I}w_i/e_i}{X^{1-\eta}}+
 \frac{\sum_{i\in I}(1+\log_2(2+\omega(\operatorname{odd}(b_i))+\#\{j:C_{ij}>0\}))}{H^2}>1.
$$
指数、底、親数を同じ判定式に入れた。一般の核に N の下限を仮定せずに使う場合には (1) を用いる。

各親の次数は $r_i\le h+\omega(\operatorname{odd}(B))$ でも抑えられる。例えば $|I|\le H$、$\log_2(2+h+\omega(\operatorname{odd}(B)))\le H/4$ なら N の下限の下で少なくとも一つの親は
$\log p_i\ge X^{1-\eta}/(2H)=X^{1-o(1)}$
を満たす。以前の $X^{1/4}$ と異なり指数は 1 に近づく。H の定義と仮定も変わったため一様に強いと主張するものではない。

## 4　尾が消えないとき

[前稿の集合](../tuple-density-20270101/density.md) の N 個の一項鎖に対し、核への所属を問わず親をすべて集めれば (1),(2) が使える。あるいは核を 2 の成分とこの N 本だけで構成して、核内で既に受けた分を差し引いて第 3 節を適用する。後者では $2^a+1$ から大量に受けて N の下限を失う可能性がある点に注意する。

さらに $|I|\le H$、全親で $\log p_i\le X^{1-\eta}/(2H)$ なら (2) から、ある一行だけで $r_i>2^{H/2-1}-2$。したがって単に K を大きくするだけで逃げることはできず、実際にこの数の相異なる供給先が必要になる。逆にそのような解を排除する絶対上界は得ていない。

## 参考

- [前回の固定した閾値を使った結果](../completion-20270101/parents.md)
- [算術級数の素数上界の参考文献](https://math.dartmouth.edu/~carlp/aks240817.pdf)
