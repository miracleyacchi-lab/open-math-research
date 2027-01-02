# 剰余類ごとの語数と全道の下限の強化

[偶奇列の評価](order-words.md) の記号と3配置を仮定する。$D>1$ は前半または後半の正規化分母、$T=\operatorname{ord}_D(2)$。$\lambda>1$ は $\lambda^4=\lambda^3+1$ の根、$\theta=\log_2\lambda$。以下、対数は底を明記しない場合は自然対数とする。

## 1. 共通因子による語数制約

消費幅 $W\ge3T$ の純粋な区間で、各素数が5を超えるとする。$x\mapsto2^{-1}x\bmod D$ の軌道について、法3と法5の遷移により、一周の奇数位置の間隔は全て $1\bmod4$ または全て $3\bmod4$ となる。従って軌道上の長さ $n$ の異なる偶奇列の数は $O(\lambda^n)$ である。

任意の $g\mid D$ に対して $d=\operatorname{ord}_g(2)$（$g=1$ では1）と置く。軌道上に現れる初期値は法 $g$ で高々 $d$ 種類である。同じ類にある二つの初期値が同じ $n$ 桁の語を生むとき、差は $2^n$ と $g$ の双方で割れる。$g$ は奇数なので $n=\lceil\log_2(D/g)\rceil$ とすれば $2^n g\ge D$。従って初期値が等しくなる。$n=0$ は空語一つとする。軌道の相異なる $T$ 点を数えると
$$
 \boxed{T\ll d(D/g)^\theta.}
$$
特に前半の長い区間にも適用できる。ある約数 $g$ で $\operatorname{ord}_g(2)=o(g^\theta)$ なら以前の位数上界を改善する。

## 2. 後半の短い合成数周期と連立

$D=G>1$ とする。$k=\lceil\log_2G\rceil$、$E_0=G-2^{k-1}$ とし、$G<2^\ell E_0<2G$ となる $\ell\ge2$ を取る。$P=2^\ell-1$、$g=\gcd(P,G)$、$t_0=k+\ell-1$ とする。[前稿第4節](order-words.md) より
$$
 g\le3\sqrt G,\qquad
 f(t_0)=P,\quad f(t)=\lfloor 2^t/G\rfloor+1 .
$$
実際 $a=(k-1)\bmod\ell$ とすると $g$ は $2^a+E_0$ と $1+E_0 2^{\ell-a}$ の双方を割る。$E_0>\sqrt G$ なら $P<2\sqrt G$、それ以外は $2^a\le\sqrt G$ か否かで二式を使い分ければよい。

$L=g\,\operatorname{lcm}(T,\ell)$ とする。$2^{L/g}-1$ は $\operatorname{lcm}(G,P)$ の倍数で、二項展開から $GP\mid2^L-1$。従って $f(t_0+jL)$ は $j\ge1$ で奇合成数となり、[床関数の飛び越し禁止](floor-return.md) から $W<t_0+L$ である。

$W\ge3T$ なら、$d=\operatorname{ord}_g(2)$ が $T$ と $\ell$ の双方を割るので第1節により
$$
 L\le gT\ell/d\ll \ell G^\theta g^{1-\theta}
 \ll G^{(1+\theta)/2}\log(2G).
$$
一方 $W<3T$ なら [前稿第6節](order-words.md) より $W\ll G^\theta$。3と5を含む場合はその末尾を切ってから二分岐を適用し、最後に $O(\log(2G))$ を戻す。$G=1$ の幅は高々1である。よって $\rho=(1+\theta)/2$ として
$$
 \boxed{W\ll G^\rho\log(2G),\qquad \rho=0.732479\ldots .}
$$

## 3. 全道への帰結

閾値を横切る一歩の消費は $\log_2(4H)$ 以下、後半の各区間を出る一歩は $\log_2(2G)$ 以下。異なる区間の $G$ は少なくとも3倍ずつ増加するため、全道の消費は $S_{l+1}\le h+O(H^\rho\log(2H))$。$m-1<S_{l+1}+\log_2 H$ から
$$
 \boxed{H\gg (m/\log(2m))^{1/\rho}\gg m^{1.36}.}
$$
最後の丸めは $\lambda<1.381$ と $1381^{17}<2^8\,1000^{17}$ から $\theta<8/17$、$\rho<25/34$ を用いる。$H=C_\epsilon 2^R/L_{\rm off}$、$1\le L_{\rm off}<2$ より
$$
 \log_2 C_\epsilon+R
 \ge \frac{2}{1+\theta}(\log_2 m-\log_2\log(2m))-O(1).
$$
従って $C_\epsilon=O(m^\alpha)$、$R\le\beta\log_2 m+O(1)$ が同時に成り立つ無限列なら $\alpha+\beta\ge2/(1+\theta)=1.365226\ldots$。合成数の場合には [上端の約数分解](composite-cofactor.md) がさらに強い制約を与える。

$H$ を独立に上から抑える評価はない。$R$ が $m$ に比例する場合などは上の必要条件を満たし得る。3配置の全面排除と原問題の有限性・無限性は未証明である。
