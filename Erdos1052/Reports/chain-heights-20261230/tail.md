# 長い鎖の総寄与の冪評価と短い方からの順位

全節で GRH を仮定しない。[定義](supply.md) の記号を用いる。以下の定数は解 $n$ に依存しない。

## 1. 長い鎖を同時に捨てるコスト

**定理 1.** 整数 $L\ge3$ に対し
$$
 \sum_{\ell\ge L}\log B\le\sum_{\ell\ge L}\frac2{x-1}
     \ll L^{-1/4}\log(2L).                                       \tag{1}
$$
長さ $L$ 以上の鎖が少なくとも一本あれば、左辺に $\log(Y/E)$ を加えても同じオーダーである。

**証明。** $z=x-1$ とおく。先頭の底 $p\mid x$ について $1+2^{\operatorname{ord}_p2}z$ も $p$ の倍数なので、$\ell\le\operatorname{ord}_p2\le p-1\le z$ である。ゆえに $z\ge L$。$A(t)$ を該当する $z\le t$ の個数とし $D=\lfloor\sqrt t\rfloor$ とする。

[Montgomery の大篩、Croot–Elsholtz の Theorem 1, p.244](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers16actamathhungarica.pdf#page=2) を使う。奇素数 $p$ では $1+2^jz$ の最初の $L$ 項で $\nu_L(p)=\min(L,\operatorname{ord}_p2)$ 個の剰余類が禁じられる。$p=2$ は $\nu_L(2)=0$ としてもよい。一つでも該当する項のある鎖を $p\le D$ の各素数ごとに別に数える。各素数につき高々一本である。従って
$$
 g_k(p)=\frac{\nu_k(p)}{p-\nu_k(p)},\qquad
 G_k(D)=\sum_{d\le D}\mu^2(d)\prod_{p\mid d}g_k(p),\qquad
 A(t)\le D+\frac{t+D^2}{G_L(D)}.                                 \tag{2}
$$
特に $G_3(U)\gg(1+\log U)^3$ が $U\ge1$ で成り立つ。[以前の篩の (3)](../short-chains-20261230/sieve.md) を $h=3$ で用い、$G_3(U)\ge1$ と合わせる。$p=2$ の除外数を 0 に変更しても局所定数を高々 2 倍するだけでよい。

ここからは一つの大きな素因数を取り出す。$P=\lfloor\sqrt L/8\rfloor$ とし $L$ は十分大きいとする。$P<p\le2P$ で $\operatorname{ord}_p2<u$ なら $p\mid\prod_{1\le j<u}(2^j-1)$。従ってその個数は $O(u^2/\log P)$。素数定理よりこの区間には $\sim P/\log P$ 個の素数がある。$u=\epsilon\sqrt P$ で $\epsilon>0$ を十分小さく固定すれば
$$
 \sum_{P<p\le2P}g_L(p)\gg \frac{\sqrt P}{\log P}.
$$
実際、残った素数一つにつき少なくとも $u/(2P)$ を得る。

$U=D/(2P)$ とする。各 $p$ について $r\le U,\ p\nmid r$ を満たす平方因子のない $r$ に対し $pr$ を (2) に入れる。$r$ の重みには $g_3$ だけを使う。$p\mid r$ を除いた和は $G_3(U)/(1+g_3(p))$ 以上なので $\gg(1+\log U)^3$。一つの整数 $pr\le D$ が重複する回数は $\log D/\log P$ 以下である。各表示の重みはその整数の $G_L$ における本来の重み以下だから
$$
 G_L(D)\gg\frac{\sqrt P}{\log P}\frac{\log P}{\log D}(1+\log U)^3
 \gg \frac{L^{1/4}}{\log(2L)}(1+\log(t/L))^2
 \quad(t\ge L).                                                   \tag{3}
$$
最後に $U\gg\sqrt{t/L}$、$\log D/\log P\ll1+\log(t/L)$ を用いた。

$\sum 2/z=\int_L^\infty 2A(t)t^{-2}\,dt$ に (2), (3) を代入する。$D$ の分は $O(L^{-1/2})$。残りは $\int_L^\infty dt/[t(1+\log(t/L))^2]=1$ により (1) を与える。固定した小さい $L\ge3$ は $G_L\ge G_3$ で収束する。長い鎖があれば $a\ge L-1$ より $\log(Y/E)\le 2^{1-L}$ である。

## 2. 順位と供給

$W_q$ を [供給の定理](supply.md) の量とし、
$$
 W=\min_{q=3,5}\left(W_q+v_q(Y)\log q\right).
$$
$a$ が偶数なら $3\nmid Y$、奇数なら $5\nmid Y$。従って $W\le\max(W_3,W_5)$ であり、$Y$ を使わず長さ 3 以下の供給情報だけで右から評価できる。

**定理 2.** 長さを小さい順に並べたとき
$$
 \log(2\ell_{(i)})\ll 4^{i-1}\big(\log(i+2)+W\big).               \tag{4}
$$
総本数 $b$ は右辺に現れない。さらに $0\le\lambda<\ell_{(i)}$ に対し
$$
 \log(2\ell_{(i)})\ll 2^{2(i-1)-s_\lambda}
                   \big(\lambda+\log(i+2)+W\big).                 \tag{5}
$$

**証明。** $L=\ell_{(i)}$ とする。$L\le8$ では明らかである。$L>8$ とし、長さ $L$ 未満の $u\le i-1$ 本だけを選ぶ。長さ $\lambda$ 以下の鎖は一括し、残りは先頭と末尾に分けて値順に処理する。因子数は $m=2u-s_\lambda$。偶数因子と長さ $L$ 以上の鎖の対数和を $T$ とする。$q$ は $W$ で最小を与える素数とする。
$$
 D_0=\log(32(m+1))+(\lambda+8)\log2+W,\qquad H_0=2^m D_0.
$$
もし $T\le e^{-H_0}/16$ なら、途中の分母の対数上界 $h$ を [供給の定理 `2](supply.md) と同じ方法で評価できる。実際、$R\ne2$ の場合は $h\le H_0$ を帰納仮定とすると $z\le16(m+1)e^h$。[小さい残余を含む分母の評価 (5)](growth.md) の証明はこの段階で GRH を使わない。

$R=2$ の場合、途中の鎖が必ずある。一本でも長さ $2(q-1)$ 未満なら次の選択値はその末尾以下なのでよい。そうでなければ [供給の定理 (6)](supply.md) により $q$ の冪の末尾を持つ未処理の鎖がある。**この鎖は選んだ側にある。** 末尾が $q$ の倍数なら、その $q-1$ 項前も存在すれば $q$ の倍数になってしまうため、$\ell\le q-1<L$ である。従って次の値はこの末尾以下である。最初の別鎖の供給は処理済み、自己供給は対数で $(q-1)\log2$ 以下、偶数行と二番目以降の別鎖の供給は合わせて $W$ である。ゆえに $\log z\le h+\log2+(q-1)\log2+W$。

いずれも $h'\le2h+D_0$ となり、最後まで $h\le H_0$ が従う。選んだ部分を使い切ると $R=2e^{-T}<2$ で $e^{-H_0}\le2-R\le2T$ となり矛盾。初めから選択が空でも矛盾する。よって $e^{-H_0}/16<T\ll L^{-1/4}\log(2L)$。十分大きい $L$ で $\log(2L)\ll L^{1/8}$ を使えば $\log(2L)\ll H_0$ である。$m\le2(i-1)-s_\lambda$ から (5)、$\lambda=0$ から (4) が従う。

**帰結。** $W$ に固定上限のある解の族では、$\sum_{\rm chains}1/\log\log(4+\ell)$ が一様有界であることと解の族の有限性は同値である。実際 (4) から分母が $O_W(i)$ なので、重みの和は $\gg_W\log(1+b)$。$b$ が有界なら (1) ではなく [供給の定理 `3](supply.md) で $v_q(Y)\log q$ を実際の値のまま残し、$q=3,5$ のうち $W$ を与える方を使うことで $H$ も有界になる。$E,y$ が有界なら全項が有界である。逆は明らかである。この重みの一様上界自体は証明していない。
