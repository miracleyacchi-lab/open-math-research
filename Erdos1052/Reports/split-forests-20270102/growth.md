# 平方因子が増える場合の供給量

[約数分解](divisors.md) の記号を用いる。$M\ge2$ は任意の整数とし

$$
 n_M=\#\{d\mid m:d/\operatorname{rad}(d)\ge 1+2\log_2(12M)\}.
$$

各該当 $d$ で同稿第3節の $P$ を一つ選ぶ。$j=J(P)$ とすると、同稿の対数誤差評価から
$$
 0<\log(P/2^{\varphi(d)})<3\cdot2^{(1-b)/2}\le 1/(4M),\quad b=d/\operatorname{rad}(d).
$$
一方 $L(P)P/2^{\varphi(d)}=2^{s(P)-\varphi(d)}j>1$。もし $j\le M$ なら右辺は1より大きく、既約分母が $M$ 以下だから $1+1/M$ 以上である。従って
$$
 \log L(P)\ge \log(1+1/M)-1/(4M)\ge1/(4M).
$$
全群の対数和は $\log2$ 未満なので、$j\le M$ の該当群は $4M\log2$ 個未満である。各群は別々に供給を消費する。特に $M\ge31$ なら
$$
 \log_2 J\ge (\tau(m)-1+\omega(m))\log_2 31+
 (n_M-4M\log2)_+\log_2(M/31).
$$

例えば $m=r^a$（この式の $a$ は $m$ の指数のみを表す）、$r$ は29以上の素数、$a\to\infty$ とする。$M=\lfloor a/\log a\rfloor$ とすれば、$d=r^i$ で $b=r^{i-1}$ だから $n_M=a-O(\log\log a)$。従って
$$
 t=\lceil\log_2 J\rceil\ge(1-o(1))a\log_2 a .
$$
これは $t\le 2r^a+1$ とは両立し、単独では矛盾にならない。

もう一つの帰結として、$J$ が非有界な列で $J\to\infty$ となる部分列上、$U$ 内で反復底自身の2進付値と単純底の2進付値の和はちょうど $\lceil\log_2 J\rceil$。$K_U=\sum_{p\in U}(e_p-1+v_2(p^{e_p}+1)-1)$ とすれば
$$
 K\ge K_U\ge t-|U|+\tfrac12\Omega(J).
$$
従って $K=o(t)$ の場合には $|U|\sim t$ で、$U$ 内のうち $t-o(t)$ 個は指数1かつ $p\equiv1\pmod4$ でなければならない。3配置で3,5が $U$ にないことから、これらは $p\equiv1\pmod{12}$ でもある。$\Omega(J)=o(t)$ も必要なので、$J$ の素因数の重複込み幾何平均は発散する。この場合の必要条件を満たす解は構成していない。
