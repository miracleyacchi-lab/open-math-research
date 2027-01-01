# 大きい成分に寄与が残る解列には大きな行列式 1 の小行列が必要

2027-01-01 JST。無条件の必要条件。[前回の乗法的な重み](../general-cut-20270101/aggregate.md) を $p+1$ に適用する。自然対数を使う。

## 1　主張

ユニタリ完全数の族で $\Delta_B(n)=\sum_{t>B,\ t\text{ 成分}}\log(1+1/t)$ が B とともに一様には 0 に向かわないとする。任意の $0<c<1$ に対し、ある部分列と二進区間 $[X,2X)$、$X\to\infty$ が存在し、$L=\log\log X$ と書くと、奇数供給行列 C は
$$
 m\ge\exp\left(c\frac{\log X\log\log L}{\log L}\right)
$$
次の対角成分 1 の上三角小行列を含む。行は区間内の素数成分、列は全て終点以外の底。特に $C^2$ の非零行は少なくとも m 本、C のランクは有理数体でも任意の有限体でも m 以上である。C の二乗のランクまで m 以上と結論してはいけない。

## 2　区間の選択

$c<c'<1$ を固定し、$1<\beta<\alpha<1/c'$、$\beta/\alpha<\theta<1$ を取る。$Y=\exp(c'\log X\log\log L/\log L)$ とおく。ある部分列で区間内の素数成分数が
$$
 N\ge X/((\log X)L^\beta)
$$
となる。実際、2 の冪の寄与の尾は一項、真の冪は $\sum_{p}\sum_{j\ge2}p^{-j}$ の収束により一様に小さい。該当区間が有界なら、残る尾は $\sum_{i\ge I}O(1/(i(\log i)^\beta))$ で抑えられ矛盾する。

## 3　各行から大きな供給先を選ぶ

$p+1$ の素因数がすべて Y 以下の素数 p は区間内に $o(N)$ 個しかない。実際、$p+1$ の素因数を掛けて初めて $X^\theta$ を超えた積 f は $f\le X^\theta Y<X^{(1+\theta)/2}$。$\delta=\alpha\log L/\log X$ とし、$g(1)=1,\ g(q^a)=q^{a\delta}-q^{(a-1)\delta}$ を乗法的に延長する。すると
$$
 \sum_{d\mid f}g(d)=f^\delta>L^{\alpha\theta}.
$$
$d\mid p+1$ は既約剰余類であるから、Brun–Titchmarsh の不等式（d=1 のときは素数計数上界）により件数は
$$
 \ll_\theta\frac X{\log X}L^{-\alpha\theta}
 \prod_{q\le Y,\ q\text{ 素数}}
 \left(1+\frac{q^\delta-1}{(q-1)(1-q^{-1+\delta})}\right).
$$
積の対数は $\sum_{q\le Y}(\log q)/q\ll\log Y$ により
$O((\log L)^{\alpha c'}\log\log L)=o(\log L)$。従って $\alpha\theta>\beta$ から主張を得る。

$Y<q\le\sqrt{2X}$ で $q^2\mid p+1$ となる行も合計 $O(X/Y)$ 個以下。これは $p+1\le2X$ の倍数を数えればよい。$q>Y$ がメルセンヌ素数で $q\mid p+1$ となる行も $\sum_{2^j-1>Y}2X/(2^j-1)=O(X/Y)$ 個以下。従って $N-o(N)$ 本の行で、ある終点以外の q に対し $q>Y,\ v_q(p+1)=1$ となる。完全数の等式によりその q は必ず C の列として存在する。

## 4　三角化

残る行から一つ p を選び、前節の q を対応させる。q に送る行を全て消して繰り返す。各回の削除は $2X/Y$ 本以下。選んだ順に並べれば後の行から前の列への成分は全て 0。対角成分は 1 なので行列式は 1 である。選べる個数は十分大きい X で $Y/(4\log X\,L^\beta)$ 以上で、第 1 節の式に届く。

## 5　逆方向の制約

ランクが r で一様有界なら尾が一様に消えることは、より直接にも分かる。[独立列への射影](bounds.md) で $t+1$ の 2 および選んだ r 個の奇素数の部分を u とする。各 u は異なる。任意の $0<\sigma<1$ について
$$
 \sum_{\text{奇数成分 }t} t^{-\sigma}
 \le2^\sigma\sum_u u^{-\sigma}
 \le2^\sigma\prod_{j=1}^{r+1}(1-p_j^{-\sigma})^{-1}
$$
（ここだけ $p_j$ は小さい順の全素数）。このため尾は $O_{r,\sigma}(B^{\sigma-1})$ である。これで安定無限積の場合まで消えたわけではない。

参考　[Brun–Titchmarsh の上界を扱う資料](https://math.dartmouth.edu/~carlp/aks240817.pdf)、[以前の安定成分の構成](../tuple-density-20270101/stable.md)。
