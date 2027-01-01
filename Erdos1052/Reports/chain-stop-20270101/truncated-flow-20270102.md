# 対数を切った供給等式と一方向鎖の評価

2027-01-02。部分結果。[前稿の R の下界](root-lower-chains-20270102.md)・[漸近目標](route.md)。lg は底2、ln は自然対数。

## 1　二乗項の消去

ユニタリ完全数 $N=2^a\prod_{p\in I}x_p$、$x_p=p^{f_p}$ は奇底の正確冪とする。$y_0=Z=2^a+1,\ y_p=x_p+1$、$w_{ip}=v_p(y_i)\lg p$ と置く。各奇底について $m_p=\lg x_p=\sum_i w_{ip}$、$h_p=v_2(y_p)$、$u_p=y_p/2^{h_p}$、$s_p=\lg u_p=\sum_q w_{pq}$、$A=\sum h_p=a+1$。

前稿の二乗和をそのまま展開して相殺すると $\sum_p(I_p-O_p)=R$ という恒等式に戻る。そこで全辺に同じ $F(z)=\min(t,z)$（実数 $t>0$）を適用する。
$$
S=\sum_q F(w_{0q}),\quad
A_p=\sum_i F(w_{ip})-F(m_p),\quad
B_p=\sum_q F(w_{pq})-F(s_p),\quad
K_p=F(m_p)-F(s_p).
$$
いずれも非負。内部辺が同じ重みで消え
$$\boxed{S+\sum B_p=\sum A_p+\sum K_p}.$$
$R$ の主要項を引く操作は、$z^2$ から $z^2-2tF(z)$ の等式を辺ごとに引き $2t$ で割ることと同値。大きな根の二乗寄与は残らないが S は残る。

**一様誤差。** $K=\sum K_p$ として
$$0\le K\le \frac{2\sqrt{2A\,2^t}}{\ln2},\qquad
0\le t\omega(Z)-S\le 2^t/\ln2.$$
実際 $K_p\le(t-s_p)_+$。$s_p<z$ の行数を n とすると、同じ h に対する u は相異なるので各 h で高々 $2^z$ 行。付値の昇順で第 i 項は $i/2^z$ 以上。よって $n^2\le2A2^z$。0から t まで積分して第1式を得る。第2式は $w_{0q}\ge\lg q$ と $\sum_{j\le 2^t}\lg(2^t/j)\le 2^t/\ln2$ による。

特に $t=\lg A-4\lg\lg A$（十分大きい A）なら
$$
\sum_p(A_p-B_p)=t\omega(Z)+O(A/(\lg A)^2).
$$
この誤差は $o(a/\ln a)$。ただし左辺は付値総和ではない。

## 2　複数親の移行

行ごとに $N_p=\sum_iF(w_{ip})-\sum_q F(w_{pq})$ と置くと $\sum N_p=S$。単独親なら $N_p\le K_p$。親が複数なら最大入力 b を一つ選び、残りの入力を $b_j$ とする。
$$E_p=\sum_j F(b_j)-F(\sum_j b_j)\ge0.$$
他の親が高々一つ、または残りの総量が t 以下なら0。残りの個数が r なら $E_p\le(r-1)t$。

$s_p\ge2t$ で最大出力を c とすると
$$
N_p\le E_p+(t+c-s_p)_+-(t+b-m_p)_+ .
$$
入力は $F(b)+F(m_p-b)+E_p\le 2t-(t+b-m_p)_++E_p$。出力は $c<t$ なら総量 $s_p$、そうでなければ少なくとも $t+F(s_p-c)$。この二つを引けばよい。

特に $D_p=(t+c-s_p)_+>0$ の辺が次の行 q へ進み、$s_q\ge2t$ なら、次行の最大入力は c 以上。従って次行の負項と合わせた残りは高々
$$\min(D_p,(m_q-s_p)_+).$$
各 q で選ぶ相殺辺は高々一本。同一の負項を二度使えない。$E_q$ はこの差に含めず別に計上する。

## 3　増加する一方向鎖の長さに依存しない上界

複数親の行では $f_p\ge2$。$\ell_p=m_p/2$ と置く。例外 $\ell_p-t<4h_p/3$ の行数は $O(2^t)$。偶数指数なら $h_p=1,\ \lg p<t+4/3$。奇数指数なら $f_p\ge3$、$h_p=v_2(p+1)$ なので
$$
(p+1)/2^{h_p}<2^{1+2t/3-h_p/9}.
$$
各 h で左辺は相異なる正整数なので幾何級数の和で従う。例外行で $N_p\le2t+E_p$。従って E を除く例外項の合計は $O(t2^t)$。

非例外の複数親行では $s_p\ge2\ell_p-h_p\ge2t$。$D_p>0$ なら
$$
c>s_p-t\ge2\ell_p-h_p-t\ge\ell_p+(\ell_p-t)/4 .
$$
この辺が次の行 q の指数の半分以下しか供給しない（$c\le\ell_q$）なら
$$\ell_q-t>\tfrac54(\ell_p-t).$$
これは [前稿](root-lower-chains-20270102.md) の平方根と等しい場合を含む。従ってこうした k 本の連続した辺について
$$
\sum_{i<k}D_i\le kt
\le t\log_{5/4}\frac{\ell_k-t}{\ell_0-t}.
$$
実際の平方根を $Q_i=\sqrt{x_i}$ と書けば $Q_k/Q_0>2^{((5/4)^k-1)(\ell_0-t)}$。これは必要な成長の下界。終点そのものの一様上界は出ない。

## 4　統合

非例外の複数親行から出る $D_p>0$ の辺のうち $c\le\ell_q$ のものを、辺の重複がない任意の道分割 $\mathscr P$ にする。増加性により閉路はない。残る $c>\ell_q$ の辺集合を Y とする。このとき q への該当辺は一つだけ。q が非例外の複数親なら $U_{pq}=\min(D_p,(m_q-s_p)_+)$、他は $U_{pq}=D_p$ と置く。単独親の行に対し $s_q\ge2t$ なら $N_q\le0$ だが、ここでは安全にその負項を使わない。

$$
\boxed{t\omega(Z)\le
\sum_{\#親\ge2}E_p+
t\sum_{\pi\in\mathscr P}\log_{5/4}
\frac{\ell_{\rm end}-t}{\ell_{\rm start}-t}
+\sum_{Y}U_{pq}
+O(t2^t+2^t+\sqrt{A2^t}).}
$$

例えば [層別の増幅評価](outer-bound.md) で $\Omega(E)$ が固定なら各行の $m_p=O(a)$（ここで E は戻り積であり上の $E_p$ とは別）。上記の t なら一道あたり $O((\lg a)^2)$。従って $\omega(Z)\gg a/\lg a$ の列で、$\Omega(E)$ 有界、$\sum E_p+\sum_Y U_{pq}=o(a)$ なら道数は $\gg a/(\lg a)^2$。この規模より少ない道だけでこれらを同時実現する無限族はない。

## 5　目標への向き

$H(V)=a+1-H(X)$ で X は根上の正確冪の積。上の新不等式は $\omega(Z)$ の上界側であり、必要な $H(X)\ge0.7a/\ln a$ の方向にはならない。前稿の位数上界は全解で $H(X)\le(\ln 2+o(1))a/\ln a$ なので、双方が矛盾することを独立に示す必要がある。根の少ない疎な列、道数の増大、複数親と終点の同時増大を排除できず、無限解族も未構成。

## 検算

既知の5解で各80通り。第1節の恒等式・K上界、第2節の局所式の浮動小数点検算。一般証明は検算に依存しない。

```python
from math import gcd,prod,log2,isclose,sqrt
for a,x in [(1,[3]),(2,[3,5]),(1,[9,5]),(6,[3,5,7,13]),(18,[3,625,7,11,13,19,37,79,109,157,313])]:
    z=2**a+1
    assert z*prod(q+1 for q in x)==2**(a+1)*prod(x)
    w=[[log2(gcd(y,q)) for q in x] for y in [z]+[v+1 for v in x]]
    for k in range(1,81):
        t=k/8
        def F(y):return min(t,y)
        def total(row):return sum(map(F,row))
        A=B=K=0
        for row,col in zip(w[1:],zip(*w)):
            m,s=sum(col),sum(row)
            A+=total(col)-F(m)
            B+=total(row)-F(s)
            K+=F(m)-F(s)
            if sum(v>0 for v in col)>=2 and s>=2*t:
                d=max(0,t+max(row)-s)
                b=max(col)
                rem=list(col)
                rem.remove(b)
                e=total(rem)-F(sum(rem))
                assert total(col)-total(row)<=d-max(0,t+b-m)+e+1e-9
        assert isclose(total(w[0])+B,A+K,abs_tol=1e-9)
        assert K<=2*sqrt(2*(a+1)*2**t)*log2(2.718281828459045)+1e-9
    print(2**a*prod(x),80)
```
