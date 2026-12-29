# Arbitrarily many equal factors: explicit Novák-type ±1 residue families

**定理.** 奇数l≥3が3l | 2^l+1を満たすとする。整数q≥7、q≡−2 mod l、k=q+q³+⋯+q^{l−2} に対し、Segre X=(P^{q−1})^k は全r期待次元。特にl=3^a (a≥1)の任意のaとqの無限算術級数q≡−2 mod3^aに成立する。各aで等次元balancedかつnumerically nonperfectの全階数非欠損性が得られる。これはAOPのsplitとBC一般境界の明示帰結で、文献優先権や一般AOP全域を主張しない。

## 算術
k(q)=Σ_{j=0}^{(l−3)/2} q^{2j+1}。k(−2)=−2(4^{(l−1)/2}−1)/3=(2−2^l)/3。仮定3l|2^l+1より k(−2)≡1 mod l。従ってq≡−2 mod lならl | k(q)−1。

D=1+(q−1)k=(q^l+1)/(q+1)なのでq^l≡−1 mod D。Y=(P^{q−1})^{k−1}のambient M=q^{k−1}についてM≡±1 modD（符号は(k−1)/lの偶奇）。Xのambient qMだが0<q/D<1なのでnumerically nonperfect。

l=3^a全ては仮定を満たす。a=0では2+1=3。2^{3^a}≡−1 mod3 であるから (2^{3^a})³+1=(2^{3^a}+1)((2^{3^a})²−2^{3^a}+1)、後因子は3の倍数。帰納的に3^{a+1}|2^{3^a}+1。従ってa=1,2,3,...のq残余は1 mod3、7 mod9、25 mod27、79 mod81,...であり、全て明示q≡−2 modl。

## Yの必要接rankを全称的に確認
e=1+(k−1)(q−1)=D−(q−1)。必要最大rはu=ceil(M/D)≤M/D+1。BC [Thm 1.1](https://arxiv.org/abs/2312.12335) のsubgeneric range u≤M/e−eを確認する。M/e−u ≥ M(q−1)/(De)−1。D≤kq、e≤kqなので
M(q−1)/(De) ≥ q^{k−1}(q−1)/(kq)^2.
この右辺はkq+1より厳密に大きい。実際k=qではq^{q−5}(q−1)≥q²(q−1)>q²+1。それ以降、右辺をkq+1で割った比F(k)の隣接比は
F(k+1)/F(k)=q [k/(k+1)]² [(kq+1)/((k+1)q+1)] > q[k/(k+1)]³≥7(7/8)^3>1.
k≥q≥7から成立。従ってM/e−u>e、Yのuおよびそれ以下の一般接空間独立。なおk=qの場合q≡1 mod3の以前定理を包含する。

## 真の親へ接続
±1 residueの純座標slice補題を適用。r点を最後のq coordinate slicesへr_iずつ置く。slice iはown r_i個の接空間と他r−r_i個のpure point linesが張る。前節独立性とpure vectorの商生成によりgeneric rank=min(M,r+(e−1)r_i)。q sliceの全非空rank-openは同じ点パラメータ空間で有限交叉して成立。

M=tD+1：floor=qt（全r_i=t、各rank=M−1）、ceil=qt+1（1 slice t+1、他t、全rankM）。
M=uD−1：floor=qu−1（1 slice u−1、他u、全weight≤M）、ceil=qu（全u、全weight=M+1以上）。
両critical rankの期待階数を達成し、点削除・追加で全r。

## 具体例
a=1, l=3, q≡1 mod3, k=q。
a=2, l=9, q≡7 mod9, k=q+q³+q⁵+q⁷。
a=3, l=27, q≡25 mod27, k=q+q³+⋯+q²⁵。
任意aでqに無限級数がある。aを増やすと因子数も任意に高い次数を持つ。これは巨大有限計算を伴わない全r数学証明である。一般AOPやその他の等次元rankについては別問題。Lean/H3作業なし。