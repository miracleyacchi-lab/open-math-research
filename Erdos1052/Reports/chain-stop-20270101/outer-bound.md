# 第2層以降の底の分布からの上界と戻り積の増幅限界

[前稿の漸近目標](route.md)、[供給分解](../crossing-20270101/README.md)、[層の復元](../returns-20270101/README.md)を使用。原問題は未解決。以下は探索範囲に依存しない。

## 目標の量化

自然対数を log とする。全 a での主張には反例がある。[既知の第5解](https://mathworld.wolfram.com/UnitaryPerfectNumber.html) は
$$2^{18}\cdot3\cdot5^4\cdot7\cdot11\cdot13\cdot19\cdot37\cdot79\cdot109\cdot157\cdot313.$$
$Z=2^{18}+1=5\cdot13\cdot37\cdot109$。第1層の各行の H は1なので $H(V)=19-4=15>19-12.6/\log18$。従って対象は十分大きな a での主張である。これは前稿から有限性を含意し、有限なら十分大きい a に解がなく逆も成立する。

検算コード（Python）
```python
from math import prod,log
xs=[3,5**4,7,11,13,19,37,79,109,157,313]
n=2**18*prod(xs)
assert n==146361946186458562560000
assert prod(x+1 for x in xs)*(2**18+1)==2*n
assert 5*13*37*109==262145
assert 19-.7*18/log(18)<15
```

## 根の位数を使わない上界

$N=2^a XV$ で X は Z の素因数上の全正確冪、V はそれ以外の奇数部。$H=H(V)=v_2(\sigma^*(V))$、$O(V)=2^{-H}\sigma^*(V)$。$O(X)=AB,\ O(V)=CW$ で A,C は根上、B,W は根外。$V=BW$。$n=\omega(V)>0,\ T=\operatorname{rad}(V),\ J=V/T$。
$$
L=\max\{0,n\log(n^2/(\mathrm e^2(a+1)))\}.
$$
次が全ての解について成立する。
$$
\boxed{\ \log(B/C)\le H\log2\le\log T+\log(n+1)-L\ },\qquad
CW\ge J\exp(L)/(n+1).
$$

証明。$p^f\parallel V$ に対し $h_p=v_2(p^f+1)$ は偶数 f では1、奇数 f では $v_2(p+1)$。従って $r_p=(p+1)/2^{h_p}$ は整数で同じ h の中で相異なる。$n_j=\#\{p:h_p=j\}$ として
$$\sum\log r_p\ge\sum_j\log(n_j!)\ge\sum_j n_j\log n_j-n.$$
$w_j=n_j/n$ の平均は $\mu=H/n$。$\mu>1$ なら $g_j=\mu^{-1}(1-1/\mu)^{j-1}$ と比べ、$\log u\le u-1$ を $g_j/w_j$ に適用して
$$-\sum w_j\log w_j\le-\sum w_j\log g_j
=\log\mu+(\mu-1)\log(1+1/(\mu-1))\le\log\mu+1.$$
和は正の重み上で取る。$\mu=1$ でも自明。よって $\sum\log r_p\ge L$（$H\le a+1$）。素数を昇順に並べれば $\prod(1+1/p)\le n+1$。ゆえに
$$2^H=\prod(p+1)/\prod r_p\le T(n+1)e^{-L}.$$
$B/C=V/O(V)=2^H V/\sigma^*(V)$ が残りを与える。ここまで第1層の素因数の分布は使わない。

従って $\log T\le(a+1-0.7a/\log a)\log2+L-\log(n+1)$ の領域では目標が成立する。ただしこの T の上限は一般には未証明。逆に発散解列では前稿の c を用いて
$$\log T\ge (a+1-(c+o(1))a/\log a)\log2+L-\log(n+1).$$
特に $n\ge\delta a$（固定 $\delta>0$）なら $\log T\ge n\log a-O_\delta(a)$、$n=o(a)$ でも $T\ge2^{(1-o(1))a}$。前者の主項は単純な階乗評価でも出る。上の式は同じ h の重複を明示し、実際の分布が既知なら L を $\sum\log(n_j!)$ に置き換えられる。

## 合成戻りと三分岐

層 i の直前入力を $F_{i-1}$、$F_0=Z$、層別受取積を $G_i$、$E=\prod G_i$、$X_i=F_{i-1}G_i$ とする。$m_i$ は $G_i$ の最大素因数指数（1なら0）。初出底は全て $F_{i-1}$ を割るから
$$G_i\mid F_{i-1}^{m_i},\qquad F_i\le O(X_i)<X_i.$$
$P_i=Z\prod_{j\le i}G_j$ とすると $F_{i-1}\le P_{i-1}$、$P_i\le P_{i-1}^{1+m_i}$。最大層 D に対し
$$
X_i\le ZE\le Z^M,\qquad M=\prod_{i=1}^D(1+m_i)\le2^{\Omega(E)}.
$$
この評価は同じ層への多数の異なる素数による戻りを一括処理する。$T\le V=\prod_{i=2}^D X_i$ なので
$$
(D-1)\min(\log Z+\log E,M\log Z)
\ge H\log2+L-\log(n+1).
$$
また $n\le (D-1)\omega_{\max}$、各層の底数はその入力の相異なる素因数の個数である。

* E 固定。$n\ge\delta a$ なら $D-1\ge(\delta/\log2-o(1))\log a$。疎な場合は大きな底の積が必要。
* E 発散、$\Omega(E)=k$ 固定。$E\le Z^{2^k-1}$。同じ密度条件で $D-1\ge(\delta/(2^k\log2)-o(1))\log a$。各層の初出入力からのみ戻り先を選べるので、k を予算に初出時の付値を分岐させれば固定 a で有限分岐。未払いと使用済み底を持ち、各非空層が H を最低1消費する。a 方向の停止は出ない。
* $\Omega(E)$ 発散。密度条件下では $(D-1)M\ge(\delta/\log2-o(1))\log a$。さらに $M$ が有界なら非自明な受取層数と各 $m_i$ は有界で、発散には同層内で異なる受取底の個数が非有界になる必要がある。$M$ が発散する場合に一様な上限は得ていない。

## 無限族に必要な同時条件

$V=1$ なら $H(V)=0$ なので前稿により発散列には残らない。残りでは上の T の下界と $CW\ge J e^L/(n+1)$ が同時に必要。$C\mid E$ なので E 固定かつ正密度なら $\log(W/J)\ge n\log a-O_\delta(a)$ が必要。ただし $W/J=T/B$ であり別個の費用として加算できない。無限族にはさらに各層で供給先の整合、未払いの完済、総 H の等号が必要であり、この必要条件から構成は得ていない。

## 結論

V の底の積 T が十分大きくなる可能性は残る。特に大きな h が疎な底に集中し、$r_p$ が小さい状況では上の補正は弱い。根側の式だけで T を消去しても同じ予算に戻る。漸近目標・原問題はいずれも未解決。
