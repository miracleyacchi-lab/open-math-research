# 任意集合での合同式と、複数の閾値にまたがる合流の評価

2027-01-02。部分結果。[前稿](path-cost-20270102.md)・[目標](route.md)。本稿の lg は底2、目標の log は自然対数。

## 1　任意の集合での整数式

$N=2^a\prod_{p\in I} x_p$ はユニタリ完全数、I は奇底の集合、$x_p=p^{f_p}$、$Z=2^a+1$、$h_p=v_2(x_p+1)$、$H_S=\sum_{p\in S}h_p$、$F_S=\prod_{p\in S}(1+1/x_p)$。$H_I=a+1$、$ZF_I=2^{a+1}$。$k_{pq}=v_q(x_p+1)$、$k_{0q}=v_q(Z)$ であり、各列の和は $f_q$。0 は2の行を表す。

空でない奇底集合 S と補集合 L に対し
$$D=\prod_{p\in L,q\in S}q^{k_{pq}},\qquad
 Q=\prod_{q\in L}q^{k_{0q}+\sum_{p\in S}k_{pq}}.$$
D と Q は互いに素。S の需要と供給から内部の全辺を消すと
$$ZD F_S=2^{H_S}Q,\qquad
R=2^{H_S}Q-2^aD=D(1+Z(F_S-1)).$$
従って R は正の $2^{\min(a,H_S)}$ の倍数である。$H_S\ne a$ なら Q,D は奇数なのでこの付値は正確。$H_S=a$ なら少なくとも $a+1$。各親からの流入が何回分岐して再合流しても成立する。

$F_S<2$ と $1-\prod(1-u_i)\le\sum u_i$ を $u_i=1/(x_i+1)$ に適用すると
$$2^{\min(a,H_S)}\le R\le D(1+2Z\sum_{p\in S}1/(x_p+1)).$$
特に経路上の行を S とすれば、D は前稿の $U_t$ を割る。経路外から入る奇供給は全て選択親以外の供給であり、経路内の飛び越しや戻りは D から消える。U が大きいだけで D が大きいとは限らない。

## 2　大きさの閾値に対する同時制約

$0\le t\le a$、$S_t=\{p:\lg x_p\ge t\}$、$L_t=I\setminus S_t$、$c=\lg(1+3|I|)$ と置く。$Z\le1.5\cdot2^a$ なので上式から
$$
\boxed{(t-H_{L_t}-c)_+\le \lg D(t).}
$$
実際 $\min(a,H_{S_t})\ge a-H_{L_t}$。空集合では右辺も左辺も0。より正確には $S_t\ne\varnothing$ で $H_{S_t}\le a$ なら左辺の括弧に1を加えられる。

## 3　同じ供給の重複を含む全切断の積分

$z_p=\min(a,\lg x_p)$ とし、$w_{pq}=k_{pq}\lg q$ とする。
$$
\begin{aligned}
\mathcal A&=\int_0^a(t-H_{L_t}-c)_+\,dt\\
&\le\int_0^a\lg D(t)\,dt
=\sum_{p,q\in I}w_{pq}(z_q-z_p)_+\\
&\le\sum_{q\in I}\sum_{p\in I}k_{pq}(f_q-k_{pq})(\lg q)^2=:\mathcal C.
\end{aligned}
$$
各辺は $z_p<t\le z_q$ の期間だけ現れる（端点の差は積分に無関係）。$k=k_{pq}>0$ なら $x_p+1$ は偶数で $2q^k$ の倍数。従って $x_p\ge2q^k-1>q^k$。これが最後の不等式を与える。特に単独親が正確冪の全体を支払う場合は寄与0。さらに根の支払も上界側に加えると
$$
\mathcal C\le 2\sum_q\sum_{i<j}k_{iq}k_{jq}(\lg q)^2
$$
であり、i,j は0を含む全親。多数の小口供給と少数の大口供給を同一の式で扱える。各辺の実際の上昇距離を使った中央の和の方が一般には小さい。

## 4　集中・分散の共通帰結

任意の空でない集合 S に対し $b=\min(a,\min_{p\in S}\lg x_p)$ とすると $0\le t\le b$ で $H_{L_t}\le a+1-H_S$。従って
$$
\boxed{\tfrac12(b+H_S-a-1-c)_+^2\le\mathcal A\le\mathcal C.}
$$
各行 $x_p\ge2^{h_p}-1$。例えば $h_p\ge(1/2+\epsilon)a$ の一行があるなら $\mathcal C\ge (2\epsilon^2-o(1))a^2$（固定 $\epsilon>0$、$|I|\le a+1$）。また $h_p\ge a/3$ の三行があるなら $\mathcal C\ge(1/18-o(1))a^2$。この例は一行も半分を超える必要がない。より一般に固定個数 m の各行が $a/m-o(a)$ 以上なら同じ下界の係数は $1/(2m^2)$。

従って $\mathcal C=o(a^2)$ の発散列では、どの固定個数の行でも総 H のほぼ全部を担えない。実際、そうした列があれば部分列で各行の $h_p/a$ を収束させ、極限が正の行だけを S に取る。総和の極限は1で最小極限は正となり上式に反する。行数が増えて個々の比が0になる場合にはこの議論は及ばない。

## 5　長い経路と内部戻り

上の積分式は $P_*$ も $E_{\rm int}$ も係数として使わない。V 内部で両者が大きくても、下向きの辺は積分に一切寄与せず、上向きの辺だけが寄与できる。V 内の単純な有向閉路について、全辺の $z_q-z_p$ の和は0。閉路を流れる共通の対数供給量を w とすれば、その部分による積分への寄与は $w\sum |z_q-z_p|/2$。閉路が重複するときは各辺の割当合計をその容量以下にする必要がある。純粋な循環は整数式の内側では消えるが、異なる大きさを往復すると積分には残る。

このため、上昇距離の重み付き和が $o(a^2)$ なら上記の集中を排除できるが、$P_*,E_{\rm int}$ の同時発散だけからその小ささは出ない。巨大な同層合流も残る。逆に無限族を得るには全切断の不等式だけでは足りず、各列和と総 H の等号を同じ有限整数で満たす必要がある。なお R の合同は全付値等号の帰結で、独立な十分条件ではない。

第1層の H は [前稿の評価](route.md) で $o(a)$。従って無限列なら V の H がほぼ a である。上記はこのときの分布を制約するが、$\mathcal C$ が二次以上の場合と、発散個数の行への分散を排除できていない。目標 $H(V)\le a+1-0.7a/\log a$ と原問題は未証明。

## 検算

既知の5解の全非空部分集合で第1節の等式・整除性・上界を検査。一般証明は数値検査に依存しない。

```python
from math import prod,gcd
cases=[(1,[3]),(2,[3,5]),(1,[9,5]),(6,[3,5,7,13]),(18,[3,625,7,11,13,19,37,79,109,157,313])]
def odd(x): return x//(x&-x)
for a,x in cases:
    z=2**a+1
    assert z*prod(y+1 for y in x)==2**(a+1)*prod(x)
    for mask in range(1,1<<len(x)):
        s=[y for i,y in enumerate(x) if mask>>i&1]
        l=[y for y in x if y not in s]
        d=prod(gcd(y+1,w) for y in l for w in s)
        q=prod(gcd(y+1,w) for y in s for w in l)*prod(gcd(z,w) for w in l)
        m=prod((y+1)//odd(y+1) for y in s)
        assert z*d*prod(y+1 for y in s)==m*q*prod(s)
        r=m*q-(1<<a)*d
        assert r>0 and r%min(m,1<<a)==0 and gcd(q,d)==1
        assert r*min(s)<=d*(min(s)+2*z*len(s))
    print((1<<a)*prod(x),(1<<len(x))-1)
```

出力

```
6 1
60 3
90 3
87360 15
146361946186458562560000 2047
```
