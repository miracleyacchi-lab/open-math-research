# 全ての奇素数で供給元の数を使う篩

$n=2^b\prod_{p\in P}p^{e_p}$ はユニタリ完全数。$P$ は奇素因数の集合。$D(T)$ は $n$ の全ての最大素数冪成分 $t>T$ にわたる $\sum\log(1+1/t)$。自然対数を使う。奇素数 r 全体で
$$c(r)=\#\{p\in P:e_p=1,\ r\mid p+1\}.$$
解では $c(r)\le e_r$（不在なら指数 0）。以下は [前稿](../free-20270101/sieve.md) の禁止類だけを数える方法を強化する。

## 定理

固定 $0<\alpha<1$ と $0<\delta\le1/128,\ \alpha+\delta<1$ を取る。$Y=T/4\ge 3$ とする。
$$
 L=\sum_{\substack{3\le r\le Y^\delta\\c(r)\le Y^\alpha}}\frac1r,\qquad
 H=\{r\ge3:c(r)> \max(Y^\alpha,r^{\alpha/\delta})\},\quad m=|H|.
$$
r は常に素数。$J\ge 2$ に対し
$$
 D(T)\ll_{\alpha,\delta}
 J e^{-L}+\frac{\log(3+m)}{J\log Y}
 +Y^{-\min(1/4,1-\alpha-\delta)}.
\tag{1}
$$
さらに第1項を使わず全域で
$$ D(T)\ll_{\alpha,\delta} \log(3+m)/\log Y. \tag{2}$$
注意点として (1) だけから一般の m で L 有界とはいえない。次節でこの制約を外す。

**証明。** $X\le p<2X$、X は 2 冪で $X\ge Y$。$r\le X^\delta$ かつ $c(r)\le X^\alpha$ の r に対し $r\mid p+1$ となる行を先に消す。失うのは高々 $X^{\alpha+\delta}$ 本。残る行は各奇素数で 0、上記の r ではさらに $-1$ を避ける。[二次形式の篩 (3)](../absolute-k-20261230/new/local.md) を使う（余分な篩素数は使わない）。Mertens の積から区間寄与は
$$
 \ll_\delta \frac{\exp(-L_X)}{\log X}+X^{-1/4}+X^{\alpha+\delta-1},
\quad L_X=\sum_{3\le r\le X^\delta,\ c(r)\le X^\alpha}1/r .
$$
$L_X\ge L$。また除外を免れる r は H に属し、逆数和は小さい順に m 個を取っても $\le\log\log(3+m)+O(1)$（素数定理と Mertens）。従って主項は $\ll_\delta\log(3+m)/(\log X)^2$。$X\le Y^J$ で前者、それより上で後者を足す。前者の和は実際には $O(e^{-L}\log J)$。全域で後者を使えば (2)。指数 2 以上の寄与は $O(T^{-1/2})$、偶数行は $O(1/T)$。□

## m に制限を置かない場合の選択

$D(T)\ge\epsilon>0$ なら (2) より $m+3\ge Y^{c_{\epsilon,\alpha,\delta}}$。さらに任意の固定 $A>0$ について
$$
 \sum_{\substack{r\ge3\\c(r)>\max(Y^\alpha,r^A)}}1/r
 \ge\log\log Y-O_{\epsilon,\alpha,A}(1).
\tag{3}
$$
実際 $\delta$ を $\alpha/\delta\ge A$ として選び、上の区間ごとの主項を $\ll_\delta \exp(\sum_{H}1/r)/(\log X)^2$ として足せばよい。前稿の $\frac12$ が全素数では 1 になる。禁止類 $\mathcal B$（$b$ 奇数では 5,7 mod 8、偶数では 3 mod 4）だけに第2の剰余条件を課せば同様に主項の分母は $(\log X)^{3/2}$、(3) の右辺は $\frac12\log\log Y-O(1)$。従って禁止類の底をいくら増やしても、この大きな供給を受ける部分だけで下界が必要。各固定既約剰余類でも [Williams](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf) から係数は $1/\varphi(d)$（法 d）。これは各類ごとの評価で、供給元が互いに素な集合という主張はしない。

特に $m\le Y^B$（B 固定）なら (1) で J を十分大きい定数にでき、$L=O_{\epsilon,B,\alpha,\delta}(1)$。つまり $Y^\delta$ 以下で供給が少ない素数の逆数和が有界となる。m が超多項式の場合は (3) の和を $Y^\delta$ で切れない。

## 閉鎖から来る上限

最大素因数を Q とする。Zsigmondy の定理を $r^{2e_r}-1$ に適用すると $e_r\ge2$ の奇素数 r では原始素因数が $r^{e_r}+1$ を割り、従って $2e_r+1\le Q$。例外の指数 2 と底 2 の指数 6 は対象外。同じ原始素因数を別の r も使える。さらに $r>Q/2+1$ は指数 1 の奇素数行から供給されない。

ゆえに巨大な供給が必要な各 r から少なくとも一つの $q\mid n$ に $q\equiv1\bmod 2e_r$ という制約が戻る。任意の $W>1$ で $e_r>W$ なる **異なる指数の個数** は
$$
 \le\sum_{q\mid n,\ q>2W,\ q\ {\rm odd}}\#\{d\mid (q-1)/2:d>W\}.
$$
同一指数の多重使用と Q の成長を制限できず、絶対上界にはならない。尾が一様に消える場合も前稿第5節の安定無限積が残る。