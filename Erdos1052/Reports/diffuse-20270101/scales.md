# 寄与が多数の尺度に分かれるときに必要な供給回数

自然対数を使う。$t=p^{e_p}\parallel n$ を最大素数冪成分とし $w(t)=\log(1+1/t)$。真のユニタリ完全数なら $\sum w=\log 2$。奇素数 r について
$$
 c(r)=\#\{p:e_p=1,\ p\text{ は奇素数},\ r\mid p+1\}
$$
とする。$c(r)\le e_r$（不在なら 0）。$T\ge16$、
$$
 D(T)=\sum_{t>T}w(t),\qquad
 H(T)=\sum_{c(r)>\max\{(T/4)^{1/2},\ r^{\log\log r}\}}\frac1r.
$$
H は指数 1 の行からの供給元数が、底の任意の固定べきよりも最終的に大きいものだけで測る。[前稿](../closure-20270101/heavy.md) の固定べき条件を強化する。

## 1　尾の上界

絶対定数 C で
$$
 D(T)\le C e^{H(T)}\frac{1+\log\log T}{\log T}.\tag{1}
$$

十分大きい 2 冪 X で $[X,2X)$ 内の指数 1 の奇素数底を数える。$X\ge T/2$。$z=X^{1/(128(1+\log\log X))}$ とし、$3\le r\le z$ で $c(r)\le\sqrt X$ なる r に対して $r\mid p+1$ の行を先に取り除く。損失は高々 $z\sqrt X$。他の $r\le z$ は $r^{\log\log r}\le X^{1/128}$ なので H に数えられる。

残った行に [二次形式による篩 (3)](../absolute-k-20261230/new/local.md) を適用。$X^{1/128}$ 以下の奇素数で 0 を避け、さらに上の小供給の $r\le z$ で $-1$ を避ける。Mertens の積と $(1-2/r)/(1-1/r)\le1-1/r$ から個数は
$$
 \ll X e^{H(T)}/(\log X\log z)+X^{3/4}.
$$
免除素数の補正は $\prod (1-1/r)^{-1}\ll e^{H(T)}$。X で割り、二進区間で足すと $\sum_{j\ge J}(1+\log j)/j^2\ll(1+\log J)/J$ から主張を得る。指数 2 以上の底は $\sqrt T$ で分け $O(1/\sqrt T)$、2 の成分は $O(1/T)$。小さい範囲は C に吸収する。証明は真の解以外でも、$c$ を全ての出現先で数えれば成り立つ。

## 2　多数の尺度を同時に通る場合

$A>1$、$\delta=\sup_{x\ge T}\sum_{x<t\le x^A}w(t)$ とする。$D(T)\ge\epsilon>0$ なら $\delta>0$。$0<\theta<1$ を固定し
$$
 j=\left\lfloor\frac{(1-\theta)\epsilon}{\delta}\right\rfloor,\quad
 U=T^{A^j},\quad L=\log\log T+j\log A.
$$
最初の j 区間が負担する質量は高々 $j\delta$。従って $D(U)\ge\theta\epsilon$ であり (1) から
$$
 \boxed{H(U)\ge L-\log(1+L)+\log(\theta\epsilon/C).}\tag{2}
$$
ここでは同じ底を区間ごとに重複加算していない。全ての対象底は少なくとも $\sqrt U/2$ 回の供給を実際に受ける。特に固定した T,A,$\epsilon$ で $\delta\to0$ なら
$$
 \liminf \delta H(T)\ge\epsilon\log A.
$$
まず $\theta$ を固定し $H(T)\ge H(U)$、最後に $\theta\downarrow0$ とする。

(2) の和の底数を m とする。小さい順の m 個の素数でも逆数和は $\log\log(m+3)+O(1)$ 以下なので、絶対定数 $c_0>0$ で
$$
 m+3\ge U^{c_0\theta\epsilon/(1+L)}.
$$
各対象底の指数も $\sqrt U/2$ より大きい。さらに各底には $2e_r+1$ 以上の素因数が $r^{e_r}+1$ に出現する（$e_r\ge2$ のとき Zsigmondy）。異なる行がこの素因数を共有できるため、これだけで閉鎖の矛盾は出ない。

## 3　局所積と終端の同時条件

$2^a\parallel n$、$T<2^a$、$s(T)=\#\{t\le T\}$ とする。[前稿の奇数残差](../endpoint/product.md) から $s\ge1$ なら $D(T)\ge3^{-2^{s-1}}$。$s=0$ なら $D(T)=\log2$。従って各 T で (2) の $\epsilon$ に上記を代入できる。特に $s\ge1$ なら
$$
 H(T)+2^{s(T)-1}\log 3\ge\log\log T-\log(1+\log\log T)-\log C.
$$
全成分数、分解深さ、初期付値の上限は用いない。これは局所的な二量を同時に小さくできないという必要条件であり、一方の発散を禁止する主張ではない。