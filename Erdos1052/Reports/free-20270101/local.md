# f と Ω が両方大きくても使える局所評価

[sieve.md](sieve.md) の $S_{\mathcal B}$ と同じ記号を使う。任意の $T\ge3$ に対して
$$
 D_T(n)=\sum_{p^e\parallel n,\ p^e>T}\log(1+p^{-e}),\qquad
 m=\#\{p\in P_0\cap\mathcal B\}.
$$
絶対定数で
$$
 \boxed{D_T(n)\ll\sqrt{\frac{\log(m+3)}{\log T}}}.
$$
実際 $p\le m+3$ に限った $\mathcal B$ の全逆数和は [算術級数の Mertens 定理](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf) により $\tfrac12\log\log(m+3)+O(1)$。残る m 個以下の和は 1 以下。これを前稿の全成分の尾評価に代入する。

従ってある固定 $\epsilon>0$ について $D_T(n)\ge\epsilon$ なら $m+3\ge T^{c\epsilon^2}$ となる絶対定数 $c>0$ が存在する。m は単なる f ではなく、偶数成分が供給できない特定の剰余類での異なる底の個数である。$u$ の素因数数への依存はない。

さらに任意の実数 $A\ge2$ を固定する。$T$ とともに閾値を動かすとき、$T<p\le T^A$ に限れば各篩で試す $r$ は $r\le T^{A/128}$ で十分である。二進区間の下端 $X\le p-1$ を使うと、[sieve.md](sieve.md) の第 2 節で $M=1$ として実際に $r\le X^{1/128}$ しか使っていない。従って
$$
 \sum_{T<p^e\le T^A,\ p^e\parallel n}\log(1+p^{-e})
 \ll\sqrt{\frac{\log(3+\#\{r\in P_0\cap\mathcal B:r\le T^{A/128}\})}{\log T}}
$$
も成立する。指数 2 以上は $O(1/\sqrt T)$ でまとめた。特に $A=2$ なら離れた小さい底 $r\le T^{1/64}$ の個数にも同様の必要条件が出る。この結論を $T^A$ を超える尾全体に適用することはできない。

尾が一様に消える場合はこの多項式下界の前提がない。尾が残る場合でも、多数の該当素数が実際に出現しないという上界はまだ得られていない。
