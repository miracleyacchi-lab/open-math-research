# 補遺：任意の奇ハブの係数 21 と同時予算

この補遺は「任意の奇ハブの自己供給指数と外部供給量の一様評価」の (B) を強める。同じ12行証明書を使い、別の線形最適化や探索は必要ない。$\lambda=159/100$、$Z=Z_\beta,\ r=r_\beta$。

**定理.** 任意の奇ハブ $\beta$ に対して
$$
 N_\beta\le21 Z_\beta\lambda^{r_\beta}
           <21 Z_\beta\,\beta^{(\log_2\lambda)Z_\beta}.
$$
さらに奇ハブ数を $k$、$a=v_2(n)$ とすると
$$
\sum_{\beta\in B\setminus\{2\}}
\max\!\left(0,\log_\lambda\frac{N_\beta}{21Z_\beta}\right)
\le a+1-k-r_2.
$$
これは各ハブに $a+1-k$ を別々に許すより強い、同一の普通頂点数に関する同時制約である。

**証明.** 本論で $Z\ge1$、$\beta^Z>2^r$ を示した。奇ハブの証明でのみ
$$
 c=\left\lceil\log_\beta\frac{2\beta\max(1,r)}{\beta-1}\right\rceil,
 \qquad C=2c+2
$$
と再設定する。本論 (D) の直前の $1/\beta$ は $\delta_i/\beta$ 以下だから、
$\delta_i\le (2r\beta/(\beta-1))\,\beta^{z_i-t_i}$。従って (D) 以降の (I), (II), (W) は新しい $c,C$ でも成り立つ。

$c\le Z$ を確かめる。$r\le1$ なら $2\beta/(\beta-1)\le3\le\beta^Z$。$r=2$ なら $\beta=3$ で $\beta^Z\ge9>6$、$\beta\ge5$ で $4\beta/(\beta-1)\le5\le\beta^Z$。$r\ge3$ では $2r\beta/(\beta-1)\le3r\le2^r+1\le\beta^Z$（真ん中は $r=3$ からの帰納）。よって $C\le2Z+2\le4Z$。

$K_i=2^{i\bmod2}3^{\lfloor i/2\rfloor}$。本論の初期値から、存在する $0\le i<12$ に対し
$$
 u_i+4C\le K_i(Z+C)+4C\le(5K_i+16)Z\le21\lambda^i Z.
$$
最後の12個は有理数だけで確認できる。例えば次の Python 3 の1文は真を返す。

    print(all((5 * 2**(i % 2) * 3**(i // 2) + 16) * 100**i <= 21 * 159**i for i in range(12)))

従って (W) による全長帰納で係数を $A=21Z$ とできる。
$N+5C=v_s+4C\le u_s+4C\le21Z\lambda^s\le21Z\lambda^r$。
$\lambda^r<\beta^{(\log_2\lambda)Z}$ より一つ目の不等式が従う。

各奇ハブ自身の $p^{N_p}+1$ と、各普通素数の $p+1$ はそれぞれ最低1個の2を含む。ゆえに
$k+r_2+\sum_{\beta\ne2}r_\beta\le a+1$。
個別評価の対数を取り、非負の $r_\beta$ で抑えて足せば二つ目を得る。以上はいずれも必要条件であり、$Z_\beta$ や $a$ の一様上界を与えない。

