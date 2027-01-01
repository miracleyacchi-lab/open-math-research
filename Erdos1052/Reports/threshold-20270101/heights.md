# 巨大な底とランクが同時に増加するときの供給先の高さ分布

[閾値の評価](threshold.md) と同じ記号を使う。$K\to\infty$ の解列があると仮定する。以下の o はこの極限に関するもので、$\log$ は自然対数。

## 定理

$L=\log K,\ 0<\alpha<1,\ Y=\exp(L^\alpha)$ とする。任意の定数
$$
 0<\beta<1/\log2,\quad 0<\delta<1-\beta\log2,\quad
 0<\lambda<\delta,\qquad 0<c<\lambda/2
$$
を固定する。$b(Y)\le\beta L$ の場合、十分大きな K で次が同時に成立する。

1. 小さい底の行集合 $I=\{i:p_i\le Y,\ H_i>K^\delta\}$ は
$$
 |I|\ge \big((1-\delta)/\log2-\beta-o(1)\big)L.
$$
各行で $e_i>(K^\delta-1)/L^\alpha$。
2. 全ての整数 $1\le m\le cL^{1-\alpha}$ に対し、I の**任意の m 行**は、次の列だけに制限しても有理数体上で一次独立である。
$$
 p_j>Y,\qquad H_j=\log(p_j^{e_j}+1)>\exp(\lambda L/m).
$$
従ってこのような列が少なくとも m 本必要である。特に大きい底の側で第 m 位の高さは $K^{\lambda/m}$ を超える。各 m で異なる行を選ぶことを要しない。

## 証明

$\sum_i v_2(t_i+1)=a+1$ より奇数成分数 $k\le a+1$。
$K=a-k+1+\sum_i(e_i-1)$ なので $e_i\le K+1$。小さい底では $\log H_i\le L+O(\log L)$。

まず $p_i\le Y,\ H_i\le K^\delta$ を全て取り、その積を V とする。$\log V\le YK^\delta$。残りは偶数成分を含め $j=|I|+b+1$ 個。前稿の有理数の差で
$$
 K\le3+\frac{2^j}{\log2}\big(YK^\delta+\log(2j)\big).
$$
$j=O(L)$ の範囲では両辺の対数を取って $L\le j\log2+\delta L+o(L)$。$j>2L/\log2$ なら必要な結論は直接成立する。指数の下界は $H_i\le e_i\log Y+1$ による。

次に m を固定し、指定された列に射影した m 行に極小従属な d 行があると仮定する。$1\le d\le m$。各行で消した素数の因子を重複込みで全て掛けた整数を $D'_i$ とする。$q\le Y$ の寄与は前稿の LTE の式から
$$
 \log D_i\le Y(Y\log Y+\log(2H_i)).
$$
その他の消した列は高々 $\beta L$ 本あり、各列 j で $v_{p_j}(t_i+1)\le e_j$ なので
$$
 \log D'_i\le Y(Y\log Y+\log(2H_i))+\beta L\exp(\lambda L/m).
$$
$2L^\alpha<\lambda L/m$ であるため、一様に
$\log\max(1,\log D'_i)\le\lambda L/m+O(\log L)$。

前稿第 2 節の $j=1$ の等式を $D_i$ の代わりに $D'_i$ で用いる。$H=\max H_i$ を従属集合上で取り $M=d!(2H)^d$。非消滅と Matveev の評価から
$$
 \min H_i\le\log(4dM)+C_{2d}(1+\log(2dMH))
 (\log Y)^d\prod_{i=1}^d\max(1,\log D'_i).
$$
右辺の対数は $d\lambda L/m+O((d+1)\log L)\le\lambda L+o(L)$。実際 $\log H=O(L)$、$\log C_{2d}=O(d+1)$、$m\log L=o(L)$。左辺の対数は $\delta L$ を超え、矛盾。各誤差は m の範囲で一様である。□

## 数値を固定した例

$\alpha=1/2,\ \beta=1/2,\ \delta=1/2,\ \lambda=2/5,\ c=1/6$ とする。$Y=\exp(\sqrt{\log K})$。十分大きな解で次のどちらかが必要。

- Y 超の素因数が $\frac12\log K$ 個より多い。
- 小さい底では少なくとも $0.22\log K$ 行が $H_i>\sqrt K$。その中の任意の $m\le\sqrt{\log K}/6$ 行に対し、Y 超かつ高さ $K^{2/(5m)}$ 超の列だけでランク m が実現する。

両分岐から $\liminf b(\exp(\sqrt{\log K}))/\sqrt{\log K}\ge1/6$。一般には任意の $c<1/2$ について、$\beta$ を十分小さく選んで $\delta,\lambda$ を 1 に近づけられるので
$$
 \boxed{\liminf_{K\to\infty}
 \frac{b(\exp((\log K)^\alpha))}{(\log K)^{1-\alpha}}\ge1/2.}
$$
この式は K が発散する解列があればその上での結論。右辺を達成する解列の存在を意味しない。

## 何が残るか

高さ $H_j$ は底の対数と指数の積にほぼ等しい。大きな高さを全て大きな指数とみなしてはならない。特に $e_j=1$ の巨大素数もこの列条件を満たせる。b が多い最初の分岐にも、二番目の分岐で多数の独立な供給が存在することにも、ここから上限は出ない。
