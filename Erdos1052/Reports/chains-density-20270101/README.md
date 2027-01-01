# 奇数指数の候補数、増大する戻り積、偶数指数の合同条件

2027-01-01。部分結果。[復元定理](../returns-20270101/README.md) と [前稿](../odd-density-20270101/README.md) を使う。$N=2^a\prod p^{e_p}$、$E$ は同層または前の層へ送る奇素数の重複込みの積。$\Omega$ は重複込みの素因数個数。

## 1　定量的な候補数

固定整数 $B\ge0$ とする。$a\le x$ が奇数で $\Omega(E)\le B$ の解が存在し得る指数の個数は
$$
 \boxed{\ll_B x(\log x)^{-1/2}(1+\log\log x)^B}\qquad(x\ge3).
$$
E 自体を M 以下に制限すれば $B=\lfloor\log_3 M\rfloor$ でよい。さらに復元の一意性から、この場合の解の個数は指数の個数の高々 $\lceil M/2\rceil$ 倍である。

**証明。** $\mathcal P$ を法3で2の奇素数集合とする。各 $\ell\in\mathcal P$ に対して $(2^\ell+1)/3$ を奇数付値で割る $\mathcal P$ の素数 $p_\ell$ を前稿のように一個固定する。存在は $(2^\ell+1)/3\equiv\ell\bmod3$ から従う。位数は $2\ell$ であり対応は単射で $p_\ell>2\ell$。$\ell\mid a$ かつ $p_\ell\nmid a$ なら LTE により $v_{p_\ell}(2^a+1)$ は奇数。$p_\ell$ の指数を戻りで増やすか、$p_\ell$ の行から3に送る必要がある。いずれも第1層への戻りであり、異なる $\ell$ について別々に数えられる。

奇数 n に対し $\mathcal P$ に属する相異なる素因数を頂点とし、両端が存在するとき $\ell\to p_\ell$ を結ぶ。単射かつ増加だから互いに素な道の和である（孤立点も一道）。道数を $b(n)$ とする。各末端が上述の供給を要求するため
$$
 b(a)\le\Omega(E)\le K(N).
$$

$S_B(x)=\sum_{n\le x,\ n\ {\rm odd},\ b(n)\le B}1/n$ と置く。各道で先頭から隣接二頂点ずつを組にし、奇数長なら一頂点を残す。残る頂点は高々 B 個。頂点 p の任意の正指数の逆数和は $1/(p-1)$。従って対応する組を独立に許す上界は
$$
 S_B(x)\le
 \prod_{p\le x,\ p\notin\mathcal P}(1-1/p)^{-1}
 \prod_{\ell\in\mathcal P}\left(1+\frac1{(\ell-1)(p_\ell-1)}\right)
 \sum_{j=0}^B\frac1{j!}\left(\sum_{\ell\in\mathcal P,\ \ell\le x}\frac1{\ell-1}\right)^j .
$$
最初の積は素数のみ。第二の積は $p_\ell>2\ell$ より絶対収束。[Williams, Mertens' theorem for arithmetic progressions, JNT 6 (1974)](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf) により第一の積は $O(\sqrt{\log x})$、最後の括弧は $\tfrac12\log\log x+O(1)$。

通常の個数に移るため対象 n の $\log n$ を足す。素因数の二回目以降の寄与は $x\sum_p\log p/[p(p-1)]=O(x)$。辺に接する頂点の初回寄与は
$$
 \le x\sum_{\ell\in\mathcal P}\frac{\log(\ell p_\ell)}{\ell p_\ell}=O(x)
$$
（$\log t/t$ の単調性）。残る素因数 p は孤立点か集合外なので除いても道数は増えない。よって寄与は $\sum_{m\le x,b(m)\le B}\sum_{p\le x/m}\log p\ll x S_B(x)$（m は奇数、Chebyshev の評価）。$\sqrt x$ 超では $\log n\ge(\log x)/2$ なので主張を得る。

## 2　E も増大する場合

前節で B を固定しない。$0<\theta<1/2$、$B=\lfloor\theta\log\log x\rfloor$ に対し最後の有限和は $z=2\theta$ とすると $z^{-B}\exp(z(\tfrac12\log\log x+O(1)))$ 以下。従って該当指数数は
$$
 \ll_\theta x/(\log x)^{1/2-\theta+\theta\log(2\theta)} .
$$
指数は正である。ゆえに奇数 a の密度1の部分集合上では、もし解があれば $\Omega(E)>\theta\log\log a$、従って $E>(\log a)^{\theta\log3}$ および $K(N)>\theta\log\log a$ が必要。この主張は解の存在を含まない。

他方、$a=3^j$ では $b(a)=0$ である。道数だけから有限集合まで縮めることはできない。この例は全付値条件の成立を保証しない。

## 3　偶数指数でも成立する合同条件

表の各行で $a=L u$、u が奇数で $p\nmid u$ とする。$p,q\mid2^L+1$、$p^2\nmid2^L+1$、$q\mid p+1$ を検算済み。LTE で $v_p(2^a+1)=1$。従って $p\mid E$ または $q\mid E$。どの行も E=1 を禁止し、$E<\min(p,q)$ も排除する。

|$v_2(a)$|L|p|q|
|---|---|---|---|
|0|5|11|3|
|1|14|29|5|
|2|3252|4337|241|
|3|2184|8737|257|
|4|51856|29633|449|

一般の固定2進付値で任意個の同層供給を強制する正密度の数列は前稿第3節にある。ただし奇数の証明では3が第1層にいることと、法3の非零類が二つしかないことを使う。偶数 a では3は第1層にない。表だけでは偶数全体の密度ゼロは示せない。

## 4　全付値での復元

[ソースと結果](audit.json) は JSON のキーをファイル名として空ディレクトリに展開する。Python 3 と SymPy、assert 有効で python tree.py 1 100 100000000 > ext.log、python exclusions.py > ex.log、python audit_ext.py を実行する。復元原理と素数判定は前稿と同じ。$1\le a\le100$、奇数 $1\le E\le10^8$ を対象に、初出した底の指数追加だけを分岐する。未出現の底を含む E は成功できない。終端枝290084件の内訳は未払い違反263392、2進超過26687、成功5。成功は以下。

|a|E|N|
|---|---|---|
|1|1|6|
|1|3|90|
|2|1|60|
|6|1|87360|
|18|125|146361946186458562560000|

前稿の $a\le120,E\le10^6$ と合わせても $101\le a\le120,10^6<E\le10^8$ は未検査。形式検証はしていない。全域の H(V) と K の絶対上界も同一の w を実現する無限族も未証明。
