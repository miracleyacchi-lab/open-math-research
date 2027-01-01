# 二親合流の往復の分類と第1層の円分評価

2027-01-02。部分結果。[前稿](collision-cancellation-20270102.md)・[漸近目標](route.md)・[原問題](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean)。lg は底2。

## 1　2冪指数の行

奇底 q の正確冪を $x=q^f,\ f=2^j,\ j\ge1$、$Q=q^{f/2}$ とする。奇素数 $p\mid x+1$ について
$$\operatorname{ord}_p(q)=2f,\qquad p\equiv1\pmod{2f}.$$
位数が $2f$ を割り f を割らないためである。さらに $p^l\parallel x+1$ なら位数は法 $p^l$ でも同じ。$p$ の正確冪を y とすると $v_2(y+1)=1$。従ってこの行の直接の子は巨大な2進付値を消費できない。これだけでは子の大きさを制限できない。

## 2　大きな供給を親に返す場合の分類

$c=\gcd(x+1,y)>Q$ とし、逆向きの供給量が $\gcd(y+1,x)=Q$ とする。指数2の二親合流で p が奇親の一方なら逆向き条件は自動的に成立する。$D=(x+1)/c,\ v=y/c$ と置く。v は p が q 以外から受け取る積である。

**定理。** 次のいずれかに限る。
* $(Q,c,v)=(3,5,1)$。既知解90で実現する。
* $(Q,c,v)=(7,25,5)$。$49+1=2\cdot25,\ 125+1=18\cdot7$。局所条件のみで全解の存在は主張しない。
* $v>2Q$。従って $y>2x$ で、p は複数の供給元を持つ。

特に $j\ge2$ なら Q は奇平方数なので両例外ともない。$c>Q$ となる子は高々一つ（相異なる二つの積は $Q^2+1$ より大きい）。

**証明。** $D$ は偶数で $D<Q$。$Dc\equiv1,\ cv\equiv-1\bmod Q$ より $Q\mid D+v$。和は奇数なので $D+v\ge3Q$ なら結論を得る。残りは $D+v=Q$。v と c は同じ素数の冪（v は1も可）で $v<Q<c$ より $v\mid c$。従って
$$D\mid v^2+1,\qquad v\mid D^2+1,\qquad \gcd(D,v)=1.$$
よって $K=(D^2+v^2+1)/(Dv)$ は整数。組を $s\le t$ に並べると $(s,t)\mapsto((s^2+1)/t,s)$ は K を保つ。$s>1$ なら互いに素なので $t\ge s+1$、新しい第1項は s 未満。$s=1$ なら $t=1,2$。従って $K=3$。逆に $(1,1)$ から $(s,t)\mapsto(t,3t-s)$ で全ての整列対を得る。

$Q^2+1=5Dv$ より $c=5v$。ゆえに v は1または5の冪。上述の列は $1,1,2,5,13,\dots$ で、最初の1を除きフィボナッチ数 $F_1,F_3,F_5,\dots$ である（奇数添字列の漸化式は $F_{n+4}=3F_{n+2}-F_n$）。

この列中の5の正の冪は5のみ。実際 $F_{n+5}=5F_{n+1}+3F_n$ より $5\mid F_n$ なら $5\mid n$。奇数 t について
$$F_{5t}=5F_t(5F_t^4-5F_t^2+1).$$
これは $\alpha,\beta=(1\pm\sqrt5)/2$ とし $X=\alpha^t,Y=\beta^t$ とすると $XY=-1,\ X-Y=\sqrt5 F_t$、$(X^5-Y^5)/(X-Y)=(X-Y)^4+5(X-Y)^2+5$ から従う。括弧は法5で1、$F_t>1$ なら1より大きい。従って奇数添字では $t=1$ のみ。v が1または5のとき、隣接する偶数 D はいずれも2。これで分類が従う。

## 3　合流量の補正

[前稿の記法](collision-cancellation-20270102.md)で入力二乗和を $I_q$、出力二乗和を $O_q$ とする。2冪指数の行で全ての出力素数冪が Q 以下なら、前稿の $g_q=0$ を $g_q=f/2$ に変更してよい。実際、$d=(f/2)\lg q$ として出力の各対数は d 以下、和は $s<2d$ なので
$$O_q\le d^2+(s-d)_+^2.$$
前稿の局所評価はこの不等式だけで通る。特に二親なら $I_q\ge2d^2$ で補正後 $\Delta_q=0$。従って指数2の二親合流のうち正の補正を残す必要があるのは、$c>q$ の子がある場合だけである。その子が親なら第2節の分類が適用できる。親でなければ逆向きの整除を仮定してはならない。

### 二つの指数2の二親合流が互いに供給する場合

この場合、両方の $\Delta$ を0にできる。さらに相互供給の無向グラフはマッチングであり、異なる3頂点の道は存在しない。

実際、小さい底を q、大きい底を p とする。$p\mid q^2+1,\ q\mid p^2+1$ より第2節の降下を直接 $(q,p)$ に適用できる。従って $q^2+p^2+1=3pq$ であり、両者は上述の列の隣接項。列は1の重複以外では狭義増加で、法2の列は $1,1,0$ の繰返し。よって奇素数の隣接相手は高々一つ。さらに $2q<p<3q$ である（$p=3q-s$、s は q の直前の項）。

任意の一方を $b$、相手を $b'$、$l=\lg b$、$\epsilon=\lg(1+1/b^2)$ とする。入力は二親から1ずつで $I_b=2l^2$。相手への出力は正確に $b'$ で、残りの対数の和は $2l-1+\epsilon-\lg b'$。$t=\lg(b'/b)$ とすれば
$O_b\le(l+t)^2+(l-1+\epsilon-t)^2.$
両行をまとめると t の符号は反対で、一次の t の主要部は消える。ただし定数の余裕を確実にするため、ここでは前稿の定数 C を次のように増やす。$|t|<2$、$0<\epsilon<1$、$2l\epsilon<2$ より
$I_b-O_b\ge 2l-1-16.$
よって前稿の局所式で $d=l,\ h=1,\ \Delta_b=0$ とし、局所誤差4を16に置き換えればよい。これらの対では $g_b=1$ とする。マッチングのため各行は高々一度だけ処理される。

## 4　第1層の任意の巨大素因数

$a=2^s u$、u は奇数、$Z=2^a+1$、$R=\sum_{p\mid Z}(v_p(Z)\lg p)^2$。次の評価は全 a で成り立つ。
$$
\boxed{\sqrt R\le 2^s\sqrt{\sum_{d\mid u}\varphi(d)^2}
   +3\sqrt{\tau(u)}+\lg u.}
$$
証明。$Z=\prod_{d\mid u}\Phi_{2^{s+1}d}(2)$。各 p の位数は $2^{s+1}d_p$、$d_p\mid u$。最初の $2^{2^s d_p}+1$ での付値は全て $\Phi_{2^{s+1}d_p}(2)$ に入る（より小さい添字には入れない）。残りは LTE により $v_p(u/d_p)$、全 p の対数で重み付けした残りの和は $\lg u$ 以下。最初の項の二乗和は添字ごとにまとめて $\sum_{d\mid u}(\lg\Phi_{2^{s+1}d}(2))^2$ 以下。メビウス反転で $|\lg\Phi_n(2)-\varphi(n)|\le\sum_{k\ge1}-\lg(1-2^{-k})<3$（$-\ln(1-x)\le2x$ を用いる）。二乗ノルムの三角不等式で従う。

$$
\frac{\sum_{d\mid u}\varphi(d)^2}{u^2}
=\prod_{p^e\parallel u}\left(\frac{p-1}{p+1}+\frac{2p^{-2e}}{p+1}\right).
$$
各因子は $1-2(1-p^{-2e})/(p+1)$。従って $\sum_{p\mid u}1/p\to\infty$ の列では $R=o(a^2)$。u が固定された列や素数の列ではこの方法だけで小さいオーダーにならない。また $o(a^2)$ は $o(a\lg a)$ を意味しない。

## 5　同時適用の限界

上で変更した g と $\Delta_q$ を使い、$A=a+1$、前稿の定数に12を加えた C とすると、全解で
$$
2A\lg A-CA+2\sum_q(g_q-1)_+h_q\lg q
\le
\left(2^s\sqrt{\sum_{d\mid u}\varphi(d)^2}+3\sqrt{\tau(u)}+\lg u\right)^2+\sum_q\Delta_q .
$$
これは必要条件。右辺の第1項は一般に大きく、このままでは矛盾しない。無限族側でも大きな子が別の底に進む場合、親へ戻って指数を変える場合、疎な u の場合に、上の条件と全付値等号を同時に満たす族は得ていない。[漸近目標](route.md)と原問題は未解決。

## 検算

既知解の検算と降下列の初期項の確認。証明は有限計算に依存しない。

```python
from math import gcd,prod,log2
from sympy import factorint,divisors,totient
cases=[(1,[3]),(2,[3,5]),(1,[9,5]),(6,[3,5,7,13]),(18,[3,625,7,11,13,19,37,79,109,157,313])]
for a,xs in cases:
    z=2**a+1
    assert z*prod(y+1 for y in xs)==2**(a+1)*prod(xs)
    u=a//(a&-a)
    R=sum(log2(gcd(z,x))**2 for x in xs)
    W=(a//u)**2*sum(int(totient(d))**2 for d in divisors(u))
    assert R**.5<=W**.5+3*len(divisors(u))**.5+log2(u)
    for x in xs:
        (q,f),=factorint(x).items()
        if f==1 or f&(f-1): continue
        Q=q**(f//2)
        for y in xs:
            c=gcd(x+1,y)
            if c==1:continue
            (p,l),=factorint(c).items()
            assert (p-1)%(2*f)==0 and pow(q,f,p)==p-1
            b=gcd(y+1,x)
            if b==1:continue
            D=(x+1)//c
            v=y//c
            assert (D+v)%b==0
            if b==Q and c>Q:
                assert v>2*Q or (Q,c,v) in [(3,5,1),(7,25,5)]
    print(a,round(R,5),W)
assert (7**2+1,5**3+1)==(2*25,18*7)
x,y=1,1
for _ in range(40):
    assert x*x+y*y+1==3*x*y
    for v in (x,y):
        t=v
        while t%5==0:t//=5
        if t==1:assert v in (1,5)
    x,y=y,3*y-x
```

出力（a, R, 第4節の主項の二乗）

```
1 2.51211 1
2 5.39135 4
1 2.51211 1
6 19.0846 20
18 92.03133 164
```
