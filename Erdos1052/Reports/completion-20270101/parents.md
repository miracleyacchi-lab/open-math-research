# 巨大指数を作る行の供給元にも同時に課す条件

2027-01-01 JST。以下の漸近評価には GRH を使わない。[12 月の親の評価](../common-parents-20261230/parents.md) の素数を数える部分を強化する。前稿では大きい位数を持つ候補を整数として数えた。今回は位数の一部だけを法として素数を数える。

## 1　定理

$L=\log\log X$ とし、X は十分大きい。以下の H は前稿より漸近的に大きい。
$$
 H=\exp\left(\frac{\log X\log\log L}{200\log L}\right).
$$
完全数の解において $\log(K+2)\le H$ と仮定。任意に高々 H 個の成分 $b^e$（2 の冪も可）を選び、各々 $\log b\le X^{1/4}$ とする。
これらのどれかの $b^e+1$ を割る $[X,2X)$ の相異なる素数の総数は
$$
 \boxed{O\left(\frac{X}{\log X\, L^7}\right)} . \tag{1}
$$
特に $X/(\log X\, L^2)$ 本の行から見て無視できる。前稿の H は $\exp(\log X\log L/(64 L))$ だった。除外可能な親数と条件付きで許す K を広げる代わりに、例外本数の上界は今回の用途に合わせた。

## 2　位数の素因数

$e=2^j u$、u は奇数。$b^e+1=\prod_{d\mid u}\Phi_{2^{j+1}d}(b)$ で各因子は 1 より大きい。これは原始根 $\zeta$ ごとに $|b-\zeta|>b-1$ となるため。
完全数の等式から
$$
 K=\Omega(2^a+1)+\sum_{t\ {\rm odd\ block}}(\Omega(t+1)-2),
$$
各項は非負。よって $2^{\omega(u)}\le\tau(u)\le\Omega(b^e+1)\le K+2$。選択した全ての $2e$ の素因数の和集合 P は $|P|\le3H^2$ を満たす。

$p\mid b^e+1$ のとき $d=\operatorname{ord}_p b$ は $2e$ と $p-1$ を割る。$d\le X^{1/3}$ の部分は各 d で $b^d-1$ の素因数を数え、全親で $O(H X^{2/3+1/4}/\log X)$。以下 d がこれより大きいものを扱う。

## 3　大きな法を分割する

$Y=H^3=X^{o(1)}$ とする。$r\in P,\ r>Y$ が $p-1$ を割る場合は整数として数えても $\sum_{Y<r\le2X,r\in P}2X/r\le6X/H$。残りでは d の全ての素因数が Y 以下である。重複込みでこれらを一つずつ掛け、初めて $X^{1/3}$ を超えた積 f を取ると
$$
 X^{1/3}<f\le X^{1/3}Y<X^{1/2},\qquad f\mid p-1.
$$
[Brun–Titchmarsh の不等式](https://mathworld.wolfram.com/Brun-TitchmarshTheorem.html) より各 f の素数は $O(X/(\varphi(f)\log X))$ 個。f に対する和は親の個数を掛けずに評価する。

$\delta=30\log L/\log X$ とし、$P_Y$ は Y 以下の P の部分とする。
$$
 \sum_{\substack{f>X^{1/3}\\r\mid f\Rightarrow r\in P_Y\ (r\ {\rm prime})}}
 \frac1{\varphi(f)}
 \le L^{-10}\prod_{r\le Y,\ r\ {\rm prime}}
 \left(1+\frac{r^\delta}{(r-1)(1-r^{-1+\delta})}\right).
$$
このままでは積の定数項が大きすぎるので、非負の差 $f^\delta-1$ の**乗法的展開**を用いる。すなわち上の素朴な評価は使わず、次のように数え直す。

$D(p)=\prod_{r\in P_Y}r^{v_r(p-1)}$ とする。乗法関数 g を $g(1)=1,\ g(r^i)=r^{i\delta}-r^{(i-1)\delta}$ で定める。上の f が存在すれば
$$
 \sum_{\substack{l\mid D(p)\\l\le X^{1/2}}} g(l)
 \ge\sum_{l\mid f}g(l)= f^\delta>L^{10}.
$$
従ってこの部分の総数は、各 l に Brun–Titchmarsh を適用して
$$
 \ll \frac{X}{(\log X)L^{10}}
 \prod_{r\le Y,\ r\ {\rm prime}}
 \left(1+\frac{r^\delta-1}{(r-1)(1-r^{-1+\delta})}\right).
$$
対数を取れば $\delta<1/4$ と $\sum_{r\le Y}(\log r)/r\ll\log Y$ により
$$
 \log\prod\ll\delta e^{\delta\log Y}\log Y
 \ll(\log L)^{0.45}\log\log L=o(\log L).
$$
従って積は $L^{o(1)}$。他の二つの誤差も (1) に収まる。ここで g の差を使うことは不可欠であり、単純な Euler 積で得る $\log Y$ の損失をなくした。

## 4　共通の送り手を保ったまま親を分散させる

[前回の密度定理](../tuple-density-20270101/density.md) の尾が消えない場合、ある二進区間で一項鎖の素数の集合 A が $N\ge X/(\log X L^2)$ を満たす。各 $p\in A$ は指数 1 なのでその親（p を供給する成分）は一意。

$\log(K+2)\le H$ とする。$\log b\le X^{1/4}$ の親だけを A 内の供給件数で降順に並べ、上位 $\lfloor H\rfloor$ 個の供給行を A から除く。(1) で $N'=(1-O(L^{-5}))N$ 行残る。これを A' とする。前回の [平均相対誤差定理](../tuple-density-20270101/mean.md) は下限 N の係数を 1/2 にしても証明中の定数を変えるだけで成立する。

$Q=\{q\text{ 素数}:L^{12}<q\le X^{1/L^2}\}$ から $1/(q-1)$ に比例して $k=o(\sqrt{L/\log L})$ 回独立抽出する。確率 $1-o(1)$ で相異なる組 U となり、A' 内の共通行数は
$$
 C=(1+o(1))N\prod_{q\in U}(q-1)^{-1}.
$$
各 $q\in U$ で $e_q\ge C$。同じ C 本の行の親に $\log b>X^{1/4}$ のものがなければ、異なる親の数は少なくとも
$$
 C(\lfloor H\rfloor+1)/N\ge H^{1-o(1)}.
$$
実際、残る親一個の供給量は $N/(\lfloor H\rfloor+1)$ 以下で、$k\log X/L^2=o(\log H)$。

従ってこの解列では、少なくとも次の一つが必要になる。K が $\log(K+2)>H$ を満たすか、巨大な底の親があるか、上記のほぼ全ての組で極めて多数の親が必要である。個々の親からの供給が禁止されたわけではない。K、底、親の個数のいずれも原問題では無制限なので矛盾はまだ得られない。
