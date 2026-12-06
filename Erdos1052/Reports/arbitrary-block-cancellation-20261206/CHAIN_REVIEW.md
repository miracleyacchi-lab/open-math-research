# 真正 source の切断列と、任意深さの独立ブロック族：独立監査

2026-12-06 JST。H2、Erdős #1052、絶対的な a/e 上界の証明ではない。

## 1. 今回追加して確認した初期条件

一源を (beta,gamma,n)=(2,5,a) または (5,2,e) とし、Q=beta^n+1、c=v_gamma(Q) とする。通常素数の完全森林を実際の Q の因数分解から構成する。祖先閉 cut A で消費した own/cross 指数を H(A),W(A)、残る根の積を R(A) とすると

\[
\beta^{H(A)}\gamma^{c+W(A)}R(A)=QF(A),
\qquad F(A)=\prod_{p\in A}\frac{p+1}{p}.
\]

従って forward residual は

\[
u(A)=\gamma^{c+W(A)}R(A)-\beta^{n-H(A)},
\]
\[
\boxed{\beta^{H(A)}u(A)=1+Q(F(A)-1),\qquad u(\varnothing)=1.}
\]

一頂点 p を取り除き、その smooth multiplier を M_p=beta^b gamma^w、他の frontier roots の積を C=R(A)/p とすると

\[
\boxed{\Delta'=(\Delta-C)/M_p,}
\qquad
\boxed{\beta^b u'=u+\gamma^{c+W(A)}C.}
\]

今回の実験では、これらを真正 source の全列挙 cut と一段遷移について直接整数計算で確認した。任意の初期位相を選ぶ relaxed profile を真正 source に数えていない。

## 2. 独立 source-chain 小実験

`source_probe.py` は beta=2 の n=1,...,80、beta=5 の n=1,...,32 の計112入力を、Qの因数分解から調べた。通常素数の重複供給・行内重複・source transfer interval による分類は出力 JSON に分離してある。計算上の上限は18頂点、4096 ideals、因数分解/closureに入力ごと3秒だが、今回これらによる打切りや timeout は発生していない。

必要な source transfer interval も満たしたのは次の8源だった。

| beta | n |
|---:|---|
| 2 | 2, 6, 10, 18, 22 |
| 5 | 1, 2, 4 |

75個の cut、126個の一段遷移を exact に検査した。6個の非自明 modulus 条件について ideal lattice の最長支持 chain を動的計画で計算し、観測最大は2支持だった。比較可能な共通支持 pair は2件、間の smooth multiplier が共通 cancellation gcd より小さい pair は0件だった。

これは有限検査の結果である。例えば m^(K-1)<Q という回数上界はコード内で未証明候補として検査しただけであり、観測された反例が0でも一般定理にはしない。真正 source の全深さの任意 chain に対する O_delta(1) 支持回数上界は、この監査では証明できていない。

Probe script SHA256: `beebfdd3d6a2cc3027e315683dd5134c7bfd851ffb94aaf6a5a9ae19494a64d6`。

## 3. 並行研究との適用域の照合

並行追加された [weighted-chain-cancellation-20261206/PROOF.md](https://github.com/miracleyacchi-lab/open-math-research/blob/0278529680b8d3d7e14a8ff8c53a6eaccf0894f3/Erdos1052/Reports/weighted-chain-cancellation-20261206/PROOF.md) を全文取得し、blob `b6faa04eae8e79944efd56bed915cfee4950f539` と照合した。

その設定は、同じ base A_0 から個別に admissible な、互いに素な非空ブロック B_i による Boolean family である。ブロックは任意の深さや分岐を持てる。同証明の主要 pair inequality は比較可能な cube 頂点について述べられ、そこから chain、Lubell、subcube conditioning の評価を導いている。

今回監査した拡張は、同じブロック設定での**比較不可能な pair も含む全 pair**と、そこから得られる weighted-code、全 theta の指数 tail、全体積上界である。任意の深い cut chain の増分を、同じ base で独立に動かせるブロックと見なしてはいけない。

具体的には真正 source 2^6+1=5*13 の通常枝 13→7 で、空 base から {13} は admissible だが {7} は admissible ではない。実際の深い列 empty,{13},{13,7} の二つの増分を、そのまま空 base の二つの独立座標にすることはできない。u_empty=1 を加えても、この組合せ的な違いは解消しない。

## 4. 全 pair の拡張が成立する理由

F(B_i)=s_i/T_i を既約分数とする。T_i は B_i が消費する base frontier roots の積であり、T_i>1。各 T_i の素因数は、他ブロックの分子・分母に現れない private denominator coordinates である。従って T_i は互いに素で、product T_i は base の根の積を割り、Q以下である。

異なる cube 頂点 S,T の変化ブロック集合を U=S minus T、V=T minus S とする。private denominator の一意性により F(U)≠F(V)。両者は [1,F(D)] にあり、F(D)<2 なので

\[
0<\left(\prod_{i\in S\triangle T}T_i\right)|F(U)-F(V)|
<\prod_{i\in S\triangle T}T_i.
\]

左辺は正の整数である。既約 F(U)/F(V) の分子差 D(S,T) はこの整数を割り、従来の dual-cut identity から gcd(g_S,g_T)|D(S,T) が従う。よって

\[
\gcd(g_S,g_T)<\prod_{i\in S\triangle T}T_i.
\]

さらに真正 source の F(D)-1<t/beta^d を使えば

\[
\boxed{\beta^d g_Sg_T<t^2\prod_{i\in S\triangle T}T_i.}
\]

ここから、大 g family に mu=beta^d T_threshold^2/t^2 を用いる座標射影、multiplicative ball、全 pair 積の bound が適用できる。共通 modulus の素因数が一つであることは要求しない。

## 5. 隣接差1を使えない真正 exact-E 境界

既知 exact E の (a,e)=(18,4) を用いる。この例は e<41 のためH2外である。binary source の d=6,k=3,t=61 とし、base cut を

\[
A_0=\{3,11,13,109\},\qquad
I=\{7,19,37\}
\]

とする。I 全体を一つの深いブロック B として除去する。

\[
F(B)=\frac{320}{259},\qquad T_B=7\cdot37=259,
\qquad D(B)=320-259=61.
\]

base では Delta=61,u=2379=61*39、全 cut では Delta=0,u=t=61 なので

\[
\boxed{(g_{\varnothing},g_{\{B\}})=(61,61).}
\]

従って、deep-block cube の隣接 cancellation は互いに素とは限らない。T_threshold=61 は T_threshold^2>t を満たすが、両頂点が高 g であり、半数上界は偽である。geometric mean g は61であって sqrt(61) 以下ではない。

この例は一般 weighted-code と矛盾しない。強化 effective modulus は mu=64、座標重量は259であり、必要な weighted distance 64<259 を満たす。

一般ブロックの mean bound は全 pair を数える必要があり、L=2^j とすると collision product の指数は L^2/4 である。従って

\[
\left(\prod_Sg_S\right)^{1/2^r}
\le t^{1/L}P_J^{L/4},
\qquad
\epsilon'_r=\min_{1\le j\le r}
\left(2^{-j}+\frac{j2^j}{4r}\right).
\]

一頂点ブロック専用の L(L-2)/4、または無条件の sqrt(t) 上界を、この一般ブロック設定へ輸入しない。

## 6. 新しい独立ブロック検査

`independent_check.py` は上の8真正 source の全75 idealsを base として、互いに素な非空 admissible block families を全列挙した。計926 familiesで、次元1/2/3が475/388/63。多頂点 block を含むfamilyは709、多root blockを含むfamilyは451だった。

全 pair の weighted gapを4567件、一般 block mean productを1440件確認した。隣接 gcd>1 は5件あり、上の [61,61] を独立の境界例として JSON に残した。mu>1 で2点以上を含む大 g family は17件、共通 modulus family は9件で、実際に非自明な pair/product/ball 検査になっている。

theta=1/4,1/2,4/5,5/6 の指数 tail も確認したが、非空かつ非自明な fiber capacity に入る真正 source fixture は今回も0である。空 family と、2^j<s による自明な capacity を分けて数えた。有限回帰は全域証明の代替ではない。

新ブロック checker の source/cut builder は、この監査自身の source_probe.py から複写流用した。primary audit は import していない。この流用をコードと出力に明記しており、forest builder 自体まで新しく二重独立に実装したとは主張しない。

Block checker SHA256: `e503c2c0752b00cf52cc4ce95c1a8c88e3c782ef9b79eed13c4a7902ad7ea210`。

## 7. 残る問題

今回確実に拡張できたのは、同一 base で独立に選べる任意深さのブロック族である。真正 source の初期条件は全検査で保持したが、任意の深い単一 cut chain の支持再訪回数を、root product や smooth cost へ重複なく課金する一般定理は未証明である。小実験で cheap true-source return が見つからなかったことから、その一般定理を推定して用いてはいない。
