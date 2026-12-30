# 数体の GRH による有効評価

以下、$\log$ は自然対数。$\mathcal P$ は奇素数 $p$ のうち 2 の乗法位数が $p-1$ であるものの集合とする。$\theta_2(X)=\sum_{p\le X,\ p\in\mathcal P}\log p$ と書く。

**補題（GRH 条件付き）。** $\mathbb Q$ と、全素数 $r$ に対する $F_r=\mathbb Q(\zeta_r,2^{1/r})$ の Dedekind ゼータ関数について GRH を仮定する。このとき

$$
    X\ge T=\exp(4096)\quad\Longrightarrow\quad \theta_2(X)\ge X/10.
$$

この数値は安全側に取った。以下は Hooley の分割を使った定数の導出であり、既知の最良定数を主張しない。固定した有限範囲の [鎖の整数検査](finite.md) にはこの補題を使わない。

## 1. 体と分解条件

$F_r$ は $X^r-2$ の分解体で、次数 $d_r=r(r-1)$。実際、$r$ が奇素数なら $\mathbb Q(\zeta_r)$ で 2 は不分岐であり、2 の上の素イデアルで Eisenstein が使える。$r=2$ は直接分かる。判別式 $\Delta_r$ の絶対値は

$$
 \frac{\log|\Delta_r|}{d_r}\le \log(2r^2).
$$

円分体の単位次数当たりの対数判別式は $\log r$ 以下で、相対判別式は $X^r-2$ の多項式判別式 $\pm r^r2^{r-1}$ の生成するイデアルを割る。塔の公式で上の評価になる。分岐素数は 2 と $r$ に限る。

奇素数 $p$ が $\mathcal P$ に入らないとき、ある素数 $r\mid(p-1)/\operatorname{ord}_p(2)$ がある。このとき $p\ne 2,r$ で、$p\equiv1\bmod r$ かつ 2 は $\mathbb F_p$ の $r$ 乗元である。逆も成立し、この条件は $F_r$ で $p$ が完全分解することと同値である。有限体の乗法群の巡回性と $X^r-2$ の全根の存在から従う。

## 2. 小さい $r$

$\lambda=\log X$、$z=\sqrt X/\lambda^2$、$Z=\sqrt X\lambda$、$I(X)=\int_2^X dt/\log t$ とする。[Grenié–Molteni の系 1.2](https://arxiv.org/pdf/1709.07609#page=3) で基礎体を $\mathbb Q$、共役類を恒等元だけの集合とする。完全分解する不分岐有理素数を数える関数 $P_r(X)$ に対し

$$
 \left|P_r(X)-\frac{I(X)}{d_r}\right|
 \le\sqrt X\left[
 \left(\frac{1}{2\pi}+\frac3\lambda\right)\frac{\log|\Delta_r|}{d_r}
 +\frac{\lambda}{8\pi}+\frac1{4\pi}+\frac6\lambda\right].
$$

次数で割るのは左辺の係数と右辺の両方である。$r\le z$ なら $\log(2r^2)\le\lambda$ だから右辺は $\lambda\sqrt X/4$ 以下。

同じ系を自明な拡大に適用すると $\log t\ge1000$ で
$$
 0.999\,t/\log t\le \pi(t)\le1.02\,t/\log t,\qquad I(t)\le 1.01\,t/\log t .
$$
実際 $(t-2)/\log t\le I(t)\le t/\log t+\sqrt t/\log 2+4t/\log^2t$ は区間を $\sqrt t$ で切り後半を部分積分して得る。誤差は $\sqrt t\log t$ 以下である。

$\log z\ge0.49\lambda$ より、$t\in[z,Z]$ に対し $\pi(t)\le 2.1t/\lambda$。小さい $r$ の誤差総和は $0.525 X/\lambda^2$ 以下、主項総和は
$$
 I(X)\left(\frac12+\sum_{j\ge1}\frac1{2j(2j+1)}\right)
 =I(X)(3/2-\log 2)<0.816X/\lambda .
$$
ここでは奇素数を 3 以上の全奇数で上から数え、重複もそのまま許した。

## 3. 残りの範囲

$z<r\le Z$ については $p\equiv1\bmod r$ だけを使う。[Montgomery–Vaughan の Brun–Titchmarsh 不等式（補題 10.1）](https://math.dartmouth.edu/~carlp/aks0328.pdf#page=30) より
$$
 \pi(X;r,1)\le \frac{2X}{(r-1)\log(X/r)}\le\frac{4.2X}{r\lambda}.
$$
実際 $\log(X/Z)\ge0.49\lambda$ かつ $r/(r-1)<1.01$。部分和公式によって
$$
 \sum_{z<r\le Z,\ r\ {\rm prime}}\frac1r
 \le \frac{2.1}{\lambda}(1+3\log\lambda).
$$
従ってこの範囲は $0.057 X/\lambda$ 以下である。$8.82(1+3\log\lambda)/\lambda$ は $\lambda\ge4096$ で減少し、左端でも $0.057$ 未満である。

$r>Z$ なら $p>Z$ かつ $d=\operatorname{ord}_p(2)<\sqrt X/\lambda$。対象の全ての異なる $p$ の積は $\prod_{1\le d\le\sqrt X/\lambda}(2^d-1)$ を割る。後者の対数は $X/\lambda^2$ 以下。従ってこの範囲は $2X/\lambda^3$ 個以下である。

以上を $\pi(X)$ から引き、さらに $p\le X^{0.99}$ を除く。$0.525/\lambda<0.001$、$2/\lambda^2<0.001$、$\lambda X^{-0.01}<0.001$、$2\le X^{0.99}$ より、残る個数は少なくとも
$$
 (0.999-0.816-0.057-0.003)X/\lambda=0.123X/\lambda .
$$
各項の重みは $0.99\lambda$ 以上だから主張が従う。

## 4. 漸近値を使う場合

[Hooley の定理の記述と Fan–Pollack の定理 1.1](https://arxiv.org/pdf/2505.05601#page=2) により、さらに平方因子のない指数の Kummer 体を含む通常の数体 GRH を仮定すれば
$$
 \theta_2(X)=(\mathfrak A+o(1))X,\qquad
 \mathfrak A=\prod_{r\ {\rm prime}}\left(1-\frac1{r(r-1)}\right).
$$
$g=2$ の補正係数は 1 である。これは素数を数える漸近式から部分和公式で従う。この強い仮定を使う場所は [上界の漸近的な改善](bounds.md) で明記する。
