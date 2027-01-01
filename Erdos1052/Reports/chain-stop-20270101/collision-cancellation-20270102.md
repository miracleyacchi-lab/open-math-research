# 反復素数冪の入力分割と次の行の分岐の同時評価

2027-01-02。[二乗和の前稿](collision-energy-20270102.md)、[目標](route.md)。原問題は未解決。lg は底2。

## 結論

$N=2^a\prod_{q\in I}q^{f_q}$ がユニタリ完全数とする。奇底 q への親 i からの付値を $k_{iq}$ とする。すなわち $y_0=2^a+1$、$y_i=i^{f_i}+1$（奇底 i）、$k_{iq}=v_q(y_i)$ である。$\sum_i k_{iq}=f_q$。$h_q=v_2(y_q)$、$A=\sum h_q=a+1$、$R=\sum_q(k_{0q}\lg q)^2$。

各 q で $f=f_q$ と略記し、f の最小奇素因数を r として $g_q=f/r$、奇素因数がなければ $g_q=0$ とする。
$$
J_q=(f^2-\sum_i k_{iq}^2)(\lg q)^2,\qquad
\Delta_q=[J_q-2g_q(f-g_q)(\lg q)^2]_+,\qquad \Delta=\sum_q\Delta_q .
$$
前稿の $\mathcal C\le\sum J_q\le2\mathcal C$。次の必要条件では合流の全量の代わりに $\Delta$ だけを使える。
$$
\boxed{R+\Delta\ \ge\ 2A\lg A-C A+
2\sum_q (g_q-1)_+ h_q\lg q .}
$$
ここで $C=8+2\lg\mathrm e+2\lg\sum_{j\ge1}j2^{-j/2}$。特に $R+\Delta=o(a\lg a)$ となる無限解列は存在しない。これは $\mathcal C$ 自体に上限を課さず成立する。

## 親の合同と子への供給

$q^k\mid y_i$ の各親は $x_i\equiv-1\bmod q^k$（$x_0=2^a,x_i=i^{f_i}$）。同じ q への二親では $q^{\min(k_{iq},k_{jq})}\mid x_i-x_j$。また正の付値なら $d_i=\operatorname{ord}_q(i)$（0行は底2）について $d_i$ は偶数で、親の指数 $e_i$ は $d_i/2$ の奇数倍。LTE により
$$k_{iq}=v_q(i^{d_i/2}+1)+v_q(e_i)$$
（0行の i は右辺で2、$e_0=a$）。実際 $d_i\mid q-1$ で、奇数倍に対する LTE を適用すればよい。これにより入力分割は親底・指数から決まり自由に選べない。次の証明では得られた付値を使い、親対の差の上限は仮定しない。

**補題。** q の行から一つの奇素数底に送る素数冪は $q^{f-g_q}$ 以下。

$g_q=0$ なら明らか。それ以外で $z=q^{g_q}$ とおくと
$$q^f+1=(z+1)T,\quad T=(z^r+1)/(z+1)<z^{r-1},\qquad
\gcd(z+1,T)=\gcd(z+1,r).$$
最後の等式は交代和を法 $z+1$ で見る。共通素数がなければ各奇素数冪は一方に入る。共通素数 r は LTE により $v_r(T)=1$ で、両方の分を合わせても $r(z+1)/2<z^{r-1}$。この不等式は $z\ge3$ で $r=3$ のとき成立し、r を1増すごとに右辺の増加率の方が大きい。

## 局所評価と総和

$b=\lg q,\ m=fb,\ h=h_q,\ s=\lg((q^f+1)/2^h)$ とする。入力二乗和を $I_q=\sum_i(k_{iq}b)^2$、奇底への出力二乗和を $O_q=\sum_p(k_{qp}\lg p)^2$ とする。全内部辺は総和で一度ずつ相殺され $\sum_q(I_q-O_q)=R$。

$g=g_q>0$ のとき $d=gb,\ M=m-d$ とおく。補題により出力の各対数は M 以下、総和は $s<m\le2M$。二乗和は大きい項に寄せたとき最大なので
$$
O_q\le M^2+(s-M)_+^2,\qquad I_q+\Delta_q\ge M^2+d^2.
$$
$\epsilon=\lg(1+1/q^f)$ とすれば $s-M=d-h+\epsilon$。従って
$$I_q-O_q+\Delta_q\ge 2dh-h^2-4.$$
実際、正部分の二乗を通常の二乗で上から押さえ、誤差は $2d\epsilon+\epsilon^2\le 2(m+\epsilon)\epsilon<4$。$g=0$ のとき $I_q+\Delta_q=m^2$、$O_q\le s^2$ なので同じ式が $d=b$ で成立する。

全ての場合に $d=b+(g-1)_+b$。$t_q=(q+1)/2^h$ は整数である（f が偶数なら h は1、奇数なら $h=v_2(q+1)$）。従って
$$2bh-h^2=h^2+2h\lg t_q-2h\lg(1+1/q)\ge h^2+2h\lg t_q-4.$$
最後は $h\le\lg(q+1)\le q$ による。同じ h の $t_q$ は相異なる。$n_j=\#\{q:h_q=j\}$、$\alpha_j=j n_j/A$ と置くと階乗評価 $\lg(n!)\ge n\lg n-n\lg\mathrm e$ により
$$
\sum_q(h_q^2+2h_q\lg t_q)
\ge 2A\lg A-2A\lg\mathrm e+
2A\sum_{\alpha_j>0}\alpha_j\lg\frac{\alpha_j}{j2^{-j/2}} .
$$
分母を総和で正規化し相対エントロピーの非負性を使うと冒頭の結論を得る。指数や層数による切り捨てはない。

## 具体的な残余

表は $(\lg q)^2$ を除いた値。入力分割は0行も含む。

|f|入力|J の係数|Δ の係数|
|---|---|---:|---:|
|2|1+1|2|2|
|3|2+1|4|0|
|3|1+1+1|6|2|
|4|2+2|8|8|
|5|4+1|8|0|
|6|4+2|16|0|
|6|3+3|18|2|

例えば奇素数指数 f で入力が $(f-1)+1$ なら常に Δ は0。従って $R=o(a\lg a)$ で、その型と単独親だけからなる無限列は不可能。より一般に、$a\lg a$ から $a^2$ の範囲でも、相殺後の $\Delta$ と R の和が上記下界に達しない場合は排除される。

しかし指数2の二親合流では全量が残り、$R$ も $2^a+1$ の一つの大きな素数冪だけで二次規模を取り得るため、この推論では一般の排除には至らない。無限性側でも R と Δ が十分大きいことは必要条件に過ぎず、全付値の等号を満たす解族を与えない。指定された漸近上界および有限性・無限性は未証明。

## 検算

小さい奇素数と指数に対する因子分解式、および既知の5解の局所不等式・総和の確認。一般証明は検算に依存しない。

```python
from math import prod, gcd,log2,isclose
from sympy import factorint,primerange
def cap(q,f):
    odd=[r for r in factorint(f) if r>2]
    return f//min(odd) if odd else 0
def check(q,f):
    g=cap(q,f)
    x=q**f
    y=x+1
    h=(y&-y).bit_length()-1
    u=y>>h
    if g:
        z=q**g
        r=f//g
        assert y%(z+1)==0 and y//(z+1)<z**(r-1)
        assert gcd(z+1,y//(z+1))==gcd(z+1,r)
        assert r*((z+1)//2)<z**(r-1)
    return h,u
for q in primerange(3,100):
    for f in range(1,65):check(q,f)
for a,xs in [(1,[3]),(2,[3,5]),(1,[9,5]),(6,[3,5,7,13]),(18,[3,625,7,11,13,19,37,79,109,157,313])]:
    z=2**a+1
    assert z*prod(x+1 for x in xs)==2**(a+1)*prod(xs)
    R=sum(log2(gcd(x,z))**2 for x in xs)
    net=delta=0
    for x in xs:
        (q,f),=factorint(x).items()
        h,u=check(q,f)
        g=cap(q,f)
        b=log2(q)
        i=sum(log2(gcd(x,t))**2 for t in [z]+[v+1 for v in xs])
        o=sum(log2(gcd(u,t))**2 for t in xs)
        e=max(0,((f-g)**2+g*g)*b*b-i)
        d=max(1,g)*b
        assert max(gcd(u,t) for t in xs)<=q**(f-g)
        assert i-o+e>=2*d*h-h*h-4-1e-9
        delta+=e
        net+=i-o
    assert isclose(net,R,abs_tol=1e-9)
    print(2**a*prod(xs),round(R,5),round(delta,5))
```

出力（N, R, Δ）

```
6 2.51211 0
60 5.39135 0
90 2.51211 5.02421
87360 19.0846 0
146361946186458562560000 92.03133 64.6962
```
