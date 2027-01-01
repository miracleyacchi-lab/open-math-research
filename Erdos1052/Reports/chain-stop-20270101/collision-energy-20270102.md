# 合流と分岐の二乗和、付値の任意分散に対する下界

2027-01-02。部分結果。[前稿の合流量](integrated-cuts-20270102.md)と[漸近目標](route.md)。以下 lg は底2、目標の log は自然対数。

## 1　親同士の合同条件と合流量

$N=2^a\prod_{p\in I}x_p$ はユニタリ完全数、$x_p=p^{f_p}$ は奇底の正確冪。$Z=2^a+1$、$y_0=Z$、$y_p=x_p+1$、$k_{iq}=v_q(y_i)$、$w_{iq}=k_{iq}\lg q$。行 i は0または奇底、列 q は奇底。$m_q=\lg x_q=\sum_i w_{iq}$。$h_p=v_2(y_p)$、$u_p=y_p/2^{h_p}$、$s_p=\lg u_p=\sum_q w_{pq}$、$A=\sum h_p=a+1$。

前稿の $\mathcal C=\sum_{p,q\in I}w_{pq}(m_q-w_{pq})$ に0行も加えた量を J とする。
$$\mathcal C\le J=2\sum_{i<j,q}w_{iq}w_{jq}\le 2\mathcal C.$$
親の対のうち0を含むものだけが前稿で1回、他は2回数えられたためである。

$g_{ij}=\gcd(\operatorname{odd}(y_i),\operatorname{odd}(y_j))$、$d_{ij}=\max_{q\mid g_{ij}}\max(k_{iq},k_{jq})/\min(k_{iq},k_{jq})$（空なら0）と置くと
$$J\le2\sum_{i<j}d_{ij}(\lg g_{ij})^2.$$
各列の積を小さい方の二乗に付値比を掛けて表し、二乗和を和の二乗で抑えた。$x_0=2^a$ と書けば $g_{ij}\mid x_i-x_j$。さらに $h_0=0,u_0=Z$ とすれば $g_{ij}\mid u_i-u_j$。後者は等しい奇数部の対には効かない。

別の一様評価は $r_q=\#\{i:k_{iq}>0\}$ として
$$
\mathcal C\le J\le\sum_{r_q\ge2} (1-1/r_q)m_q^2\le 4\sum_q ((f_q-1)\lg q)^2 .
$$
中央は Cauchy の不等式。$r_q\ge2$ なら $f_q\ge2$ を使った。従って最後の二乗和が $o(a^2)$ なら所望の合流量評価が従う。これを全解で証明したわけではない。

## 2　行と列の恒等式

$$
R=\sum_q w_{0q}^2,\qquad
B_2=\sum_{p\in I}(s_p^2-\sum_q w_{pq}^2),\qquad
L_2=\sum_{p\in I}(m_p^2-s_p^2).
$$
$B_2$ は奇底の行が異なる底に分配する供給の対の積を2倍した量で、層別の戻り積とは別記号である。列ごとに展開してから行ごとにまとめると
$$\boxed{J+R=B_2+L_2}.$$
$L_2$ の各項は正。深さ・循環・戻り積に制限はない。

## 3　付値が無制限個の底へ分散しても残る制約

任意の固定 $0<\theta<1$ について
$$
\boxed{2\mathcal C+R\ge B_2+\theta\sum_p h_p^2+2A\lg A-C_\theta A}
$$
が成り立つ。$C_\theta=4+2\lg \mathrm e+2\lg\big(\sum_{j\ge1}j2^{-(1-\theta)j/2}\big)$ でよい。

証明。$\epsilon_p=\lg(1+1/x_p)$ とすると $m_p=h_p+s_p-\epsilon_p$ であり、
$$m_p^2-s_p^2\ge h_p^2+2h_ps_p-4.$$
実際 $2\epsilon_p\lg(x_p+1)\le 2\lg(x_p+1)/(x_p\ln2)\le 2/\ln2<4$。同じ $h_p=j$ の $n_j$ 行は法 $2^{j+1}$ で $2^j-1$ に属し、奇数部 $u_p$ は相異なる。よってその s の和は $\lg(n_j!)\ge n_j\lg n_j-n_j\lg\mathrm e$ 以上。$\alpha_j=j n_j/A$ と置くと
$$
L_2\ge\theta\sum h_p^2+2A\lg A-(4+2\lg\mathrm e)A+
2A\sum_{\alpha_j>0}\alpha_j\lg\frac{\alpha_j}{j2^{-(1-\theta)j/2}}.
$$
分母をその総和で割り確率分布にすると、相対エントロピーの非負性（$\ln t\le t-1$ から直ちに従う）で主張を得る。

特に $n=|I|$ なら $\sum h_p^2\ge A^2/n$。$R=o(a\lg a)$ なら $\mathcal C\ge(1-o(1))a\lg a$。一方、$R=o(a^2)$ かつ $\mathcal C=o(a^2)$ なら $B_2=o(a^2)$ かつ $\max h_p=o(a)$ であり、集中は不可能。R の小ささは仮定で、Z に大きな正確冪があると使えない。

## 4　増加する個数の上位行に対する評価

$h_1\ge\cdots\ge h_n$ と並べ直し、$T_i=A-\sum_{j\le i}h_j$、$d=1+\lg(1+3n)+\sqrt{2\mathcal C}$ と置く。[全切断の評価](integrated-cuts-20270102.md)を上位 i 行に適用する。最小の $\min(a,\lg x_p)$ は $h_i-1$ 以上なので $h_i\le T_i+d$。$T_{i-1}=T_i+h_i$ より
$$
\boxed{T_i\ge 2^{-i}(A+d)-d}\quad (0\le i\le n).
$$
前稿の切断集合は任意であり、順位と底の大小が一致する必要はない。$\mathcal C=o(a^2)$ を仮定すると $d=o(a)$。例えば $i=\lfloor\tfrac12\lg(A/d)\rfloor$ は発散し、$T_n=0$ と上式から $i\le n$、$T_i\ge\sqrt{Ad}-d$。ただしこの残量は a の正の割合とは限らない。

## 5　原問題との距離

有限性側では、親対の最大公約数の二乗和を付値比込みで抑えるか、大きい反復冪の二乗和を抑える必要がある（両方とも十分条件であって必要条件とは主張しない）。その先でも、$a\lg a$ 程度の合流量は $o(a^2)$ と両立する。上の下界だけでは分散を排除できない。無限性側でも、各列の厳密な供給と $\sum h_p=a+1$ を同時に満たす非有界な解族は構成できていない。従って指定の漸近目標と原問題は未解決。

## 検算

既知の5解における二乗和の浮動小数点検算。上の証明は計算から独立。

```python
from math import prod,gcd,log2,fsum,isclose
for a,x in [(1,[3]),(2,[3,5]),(1,[9,5]),(6,[3,5,7,13]),(18,[3,625,7,11,13,19,37,79,109,157,313])]:
    z=2**a+1
    assert z*prod(y+1 for y in x)==2**(a+1)*prod(x)
    m=list(map(log2,x))
    w=[[log2(gcd(y,q)) for q in x] for y in [z]+[v+1 for v in x]]
    R=fsum(t*t for t in w[0])
    C=fsum(t*(u-t) for row in w[1:] for t,u in zip(row,m))
    J=C+fsum(t*(u-t) for t,u in zip(w[0],m))
    B=fsum(fsum(row)**2-fsum(t*t for t in row) for row in w[1:])
    L=fsum(u*u-fsum(row)**2 for u,row in zip(m,w[1:]))
    assert isclose(J+R,B+L,abs_tol=1e-9) and C-1e-9<=J<=2*C+1e-9
    print(2**a*prod(x),*(round(v,4) for v in (C,J,R,B,L)))
```

各行は N, C, J, R, B2, L2 の順。

```
6 0.0 0.0 2.5121 0.0 2.5121
60 0.0 0.0 5.3914 0.0 5.3914
90 2.5121 5.0242 2.5121 0.0 7.5363
87360 0.0 0.0 19.0846 0.0 19.0846
146361946186458562560000 48.5222 64.6962 92.0313 16.0651 140.6624
```
