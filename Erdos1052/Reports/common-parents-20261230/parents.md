# 一項鎖の素数を供給する行の制限

[重みの証明](concentration.md) と同じ記号を用いる。この節は $3\mid n$ でもよい。素数そのものが成分であるとき $x\in O,\ e_x=1$ であり、積の $x$ 進付値を取れば、$x\mid b^e+1$ となる成分 $b^e$ はただ一つである。この成分を $x$ の親、$b$ を親の底と呼ぶ。$b=2,\ e=a$ を含む。親が多数の異なる $x$ を供給することは許している。

## 1. 指定した共通因子を持つ場合

$X\ge3$、$D$ を奇正整数とする。固定した親 $b^e$ に対して $x\in[X,2X)$ が素数、$D\mid x+1,\ x\mid b^e+1$ である個数は
$$
 \le\sum_{\substack{d\mid2e,\ d\nmid e,\ d<2X\\(d,D)=1}}
 \min\left(1+\left\lfloor\frac{X}{dD}\right\rfloor,
   \left\lfloor\frac{\log(b^{d/2}+1)}{\log X}\right\rfloor\right).           \tag{1}
$$
実際、$d=\operatorname{ord}_x b$ は $2e$ を割り $e$ を割らない。従って $d$ は偶数で $b^{d/2}\equiv-1\bmod x$。$d\mid x-1$ と $D\mid x+1$ により $(d,D)=1$。中国剰余定理による 1 個の類と、同じ $d$ に対する素数の積が $b^{d/2}+1$ を割ることを併用すればよい。特に $b\mid x+1$ のとき $c=(x+1)/b$ に対し $x\mid c^e+1$ も必要である。

$b\equiv7\bmod8$ の素数かつ $b\mid x+1$ なら
$$
 x\equiv1\bmod4,\qquad v_2(x-1)=1+v_2(e).
$$
実際 $x\equiv3\bmod4$ なら平方剰余の相互法則で $(b/x)=-(x/b)=1$。このとき $-1$ は平方非剰余なので矛盾。$x\equiv1\bmod4$ なら $(b/x)=(x/b)=-1$ なので $d$ は $x-1$ の 2 部分をすべて含む。$d\mid2e,\ d\nmid e$ と合わせる。[parents.py](parents.py) は既知の 5 解と、指定した小さい $b,e$ の例で (1) の各項とこの条件を整数演算で点検する。

## 2. 親が使える位数の素因数を $K$ から抑える

すべての成分 $b^e$ について
$$
 \tau(\operatorname{odd} e)\le \Omega(b^e+1)\le K+2,\qquad
 \omega(2e)\le 1+\frac{\log(K+2)}{\log 2}.                        \tag{2}
$$
$\tau$ は約数個数、$\Omega$ は重複込み、$\omega$ は相異なる素因数の数。$e=2^j u,\ u$ 奇数とすると $b^e+1=\prod_{d\mid u}\Phi_{2^{j+1}d}(b)$。円分多項式の各因子は 1 より大きい整数である。実際すべての該当する 1 の冪根 $\zeta$ は 1 と異なるので $|b-\zeta|>b-1\ge1$。一方、完全性の等式で素因数を数えれば
$$
 K=\Omega(2^a+1)+\sum_{t\in O}(\Omega(t+1)-2)
$$
で、右辺の各項は非負。$2^{\omega(u)}\le\tau(u)$ と合わせれば (2) を得る。この段階に $a$ 自体の上界は要らない。

## 3. 多数の親をまとめて除く

$L=\log X$ とし、十分大きな $X$ について
$$
 H=H(X)=\exp\left(\frac{L\log\log L}{64\log L}\right).
$$
$H$ は最終的に増加し、任意の固定 $A>0$ に対し $(\log X)^A=o(H)$、$H=X^{o(1)}$。

**補題.** $\log(K+2)\le H$ とする。$\log b\le X^{1/4}$ を満たす親の底を任意に高々 $H$ 個選んでも、それらから供給される素数 $x\in[X,2X)$ の総数は
$$
 O\left(\frac X{(\log X)^{5/2}}\right).                          \tag{3}
$$
定数は解、底の選択、指数に依存しない。

**証明.** $d\le X^{1/3}$ なら (1) の積による評価だけで、$d$ の整数全体と選んだ親を合わせて
$$
 \ll H X^{2/3+1/4}/\log X
$$
で十分。$d>X^{1/3}$ なら (2) から $d$ の素因数は、選んだ各 $2e$ の素因数の和集合 $\mathcal P$ に入る。$|\mathcal P|\le3H^2$。$d\mid x-1$ により固定 $d$ で候補数は $2X/d$ 以下。ここで親ごとに個数を足す必要はない。

$\delta=12\log L/L,\ \sigma=1-\delta$ として
$$
 \sum_{\substack{d>X^{1/3}\\p\mid d\Rightarrow p\in\mathcal P}}\frac1d
 \le L^{-4}\prod_{p\in\mathcal P}(1-p^{-\sigma})^{-1}.
$$
$Y=H^3$ とする。$p>Y$ による対数への寄与は $O(H^2Y^{-\sigma})=o(1)$。小さい方は $\sigma\ge3/4$ として、対数展開の 2 次以上が $O(1)$ だから
$$
 \log\prod_{p\in\mathcal P}(1-p^{-\sigma})^{-1}
 \le \log\log Y+O(1)+O(\delta \exp(\delta\log Y)\log Y).
$$
ここで素数逆数和の Mertens 公式と
$p^\delta-1\le\delta(\log p)\exp(\delta\log Y)$、$\sum_{p\le Y}\log p/p\ll\log Y$ を使った。後者は $m<p\le 2m$ の素数の積が $\binom{2m}m\le4^m$ を割ることを二進区間で足せば従う。Mertens 公式は [Languasco–Zaccagnini 式 (1)](https://arxiv.org/pdf/0906.2132#page=1) で例えば法 3 の両単元類を足せばよい。

$\delta\log Y=(9/16)\log\log L$ なので、この対数上界は $(1+o(1))\log L$。従って大きい $d$ の寄与は $O(XL^{-3+o(1)})$ で足りる。小さい $d$ の寄与と合わせて (3) を得る。

## 4. 共通に供給する多数の行への適用

$x\in O\cap[X,2X)$ が素数である場合だけを考える。$\log(K+2)\le H$ なら、底 $b\le H/2$ のすべての親と、残った $\log b\le X^{1/4}$ の親のうちこの区間に供給する件数の多い順に $\lfloor H/2\rfloor$ 個までを選ぶ。合計は $H$ 以下である。(3) によってこれらが供給する $x$ を取り除く。残りでは

- 親の底は $H/2$ より大きい。とくに $2^a+1$ の行からの供給はない。
- $\log b\le X^{1/4}$ の親が一つで供給する件数は $2X/H$ 以下。これは最初に選んだ上位の親と合わせて件数が $X$ を超えないためである。ここでは $X$ を 2 の冪としている。

従って残りの中の任意の $X/\sqrt H$ 個以上の $x$ に対して、$\log b>X^{1/4}$ なる親が少なくとも一つ存在するか、少なくとも $\sqrt H/2$ 個の異なる親が必要である。

[共通供給の証明](escape.md) では、$\log(K+2)>H$ の場合も含めた三つの選択肢を残す。$K$ や $b$ が初めから小さいと仮定して解を排除する議論にはしていない。
