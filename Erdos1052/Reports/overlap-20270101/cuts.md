# 複数の閾値を横切る同じ供給の数え方

2027-01-01 JST。$n=2^a\prod_{i=1}^k t_i,\ t_i=p_i^{e_i}$ をユニタリ完全数とする。$p_1<\cdots<p_k$ は奇素数。$t_0=2^a,\ p_0=2$。$\prod_{i=0}^k(t_i+1)=2n$。自然対数を使う。$K=\Omega(n)-2\omega(n)+3=a-k+1+\sum_i(e_i-1)$。以下 i の和は特記しない限り奇数成分で取る。

## 1　各境界の正味の量

$w_{ij}=v_{p_j}(t_i+1)\log p_j$（$i\ge0,\ j\ge1$）とする。対角は零。各列の和は $e_j\log p_j$。奇数行 i の列和との差は
$$
 d_i=\log t_i-\sum_{j=1}^k w_{ij}
 =v_2(t_i+1)\log2-\log(1+1/t_i)\ge\log(3/2).
$$
$0\le l\le k$ に対し
$$
 A_l=\sum_{0\le i\le l<j}w_{ij},\qquad
 B_l=\sum_{1\le j\le l<i}w_{ij}.
$$
$A_l$ だけが偶数からの供給を含む。内部項を相殺すれば
$$
 A_l-B_l=\sum_{j>l}d_j.
$$
従って $p_l\le Y<p_{l+1}$（$p_{k+1}=\infty$）なら
$$
 b(Y)\log(2Y/(Y+1))\le A_l-B_l\le A_l.
$$
$A_0=\log(2^a+1)$、$A_k=B_k=0$。個数の上限には偶数行も必ず含める。

## 2　複数の境界での重複の厳密な補正

$0\le l_1<\cdots<l_h\le k$ を任意に選ぶ。$D$ をこれらのどれかを上向きに横切る辺の重みの総和（一辺一回）とする。
$$
 D=\sum_{v=1}^h A_{l_v}
 -\sum_{v=1}^{h-1}\sum_{i\le l_v,\ j>l_{v+1}}w_{ij}.
$$
一辺が覆う境界は連続区間であり、s 個を覆えば隣接する共通部分にちょうど s−1 回入るからである。さらに $l_0=-1$ とすれば
$$
 D=\sum_{v=1}^h\sum_{l_{v-1}<i\le l_v,\ j>l_v}w_{ij}.
$$
これは各供給を初めて横切る境界に割り当てる式。$i>0$ の寄与は $e_i\ge2$ の底だけから来る。指数 1 なら $p_i+1$ の奇素因数は $p_i$ より小さい。従って
$$
 D\le\log(2^a+1)+\sum_{e_i\ge2}(\log t_i-d_i).
$$
一方、各境界の $b(Y)$ の下界を重複補正なしに D の下界として加算することはできない。

## 3　一つの境界だけで K を上から抑える

$M=\max_l A_l$ とする。全ての j に対し
$$
 e_j\log p_j
 =\sum_{i<j}w_{ij}+\sum_{i>j}w_{ij}
 \le A_{j-1}+B_j\le2M-\sum_{i>j}d_i.
$$
一つの列について二つの項は供給元が異なる。このため
$$
 \boxed{K\le a-k+1+
 \sum_{j=1}^k\left(\frac{A_{j-1}+B_j}{\log p_j}-1\right)
 \le a+1+2M\sum_{j=1}^k\frac1{\log p_j}.} \tag{1}
$$
$k\le a+1$ で、$p_j\ge j+2$ を使い $\sqrt{k}$ の前後に分ければ $\sum1/\log p_j\ll k/\log(k+2)$。$M\ge a\log2$ なので絶対定数で
$$
 K\ll M^2/\log(2+M),\qquad M\gg\sqrt{K\log(2+K)}.
$$
偶数行を除いた上向きの最大同時供給を $W=\max_l\sum_{1\le i\le l<j}w_{ij}$ とすれば
$$
 K\ll a(a+W)/\log(2+a).
$$
a が小さい場合も定数に含めた。特に $a=o(\sqrt{K\log(2+K)})$ なら $W\gg K\log(2+a)/a$。多数の異なる境界で独立に大きな量が必要だとは言っていない。

## 4　向きが逆の流れも同じ境界で必要になる

$A_l=M$ で $B_l\ge M-\log(2^a+1)$。さらに任意の l で
$$
 B_l-\sum_{1\le i\le l<j}w_{ij}
 =\sum_{i\le l}d_i-\sum_{j\le l}w_{0j}.
$$
小さい底への偶数行の付値は $q\mid 2^a+1$ のとき
$v_q(2^a+1)\log q\le (q-1)\log2+\log(2a)$。実際 $d=\operatorname{ord}_q(2)$ は $2a$ を割り、$2^{2a}-1$ に LTE を使えばよい。従って Y 以下の偶数供給は $Y(Y\log2+\log(2a))$ 以下。大きな上向き供給を偶数行からの供給と二重に数えてはならない。

## 限界

(1) は $b(Y)$、最大素因数、全ランクを使わないが、M は解ごとの量である。M の絶対上界を仮定すると $a\le M/\log2$ も従うため、この仮定はすでに強い。M が発散する場合の排除は未証明。
