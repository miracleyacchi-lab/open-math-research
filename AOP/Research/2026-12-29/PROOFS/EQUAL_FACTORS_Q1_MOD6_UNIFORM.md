# 等次元balancedの無限全r非欠損族：q≡1 mod6

**定理.** q≥7、q≡1 mod6の任意の整数（素数不要）に対し、Segre X=(P^{q−1})^q は全階数のsecantが期待次元。これは以前の±1 residue splitとBlomenhofer–Casarotti一般不欠損境界の明示的系。先行文献全体に対する優先権、不完全AOPの全解決、Lean受理は主張しない。

## 正確なcritical ranks
最後のfactorを除いた Y=(P^{q−1})^{q−1} を用い、M=q^{q−1}、e=1+(q−1)^2=q²−2q+2、D=e+q−1=q²−q+1。q³+1=(q+1)D からq³≡−1 modD、q⁶≡1 modD。6|q−1なのでM≡1 modD。t=(M−1)/Dは整数。Xのambient qMだから
floor(qM/D)=qt、ceil(qM/D)=qt+1
（0<q/D<1）。これはnumerically perfectではない。AOP Thm5.2直接の床rankはqtであり、δ=0、直接の充満保証はqt+qだが、下記で真のceil qt+1を証明。

## 階数仮定をBCで全称的に確認
YのSegre coneはproduct GLによって不変かつambientはirreducible module。BC [Theorem 1.1](https://arxiv.org/abs/2312.12335) から s≤M/e−e の一般s接空間は独立。必要なt,t+1について、
M/e−(t+1)=M(q−1)/(D e)−1+1/D
> q^{q−5}(q−1)−1
≥ 6 q²−1 > e,
ここでD<q²、e<q²、q≥7からq−5≥2、q−1≥6。従って両rankはBCの確実領域。

## 同一実物理点のslice構成
r点を最後のq次元factorの各coordinate sliceへr_i点ずつ配置。slice iへの実接空間和はown r_i full Y tangentsと他のr−r_i pure point lines。own tangents独立は非空open、pure linesは商を張るため期待値まで追加できる。全sliceの非空rank-openを同一全点パラメータ空間で有限交叉し、各slice generic rank=min(M,e r_i+r−r_i)を同時達成。

floor r=qt：全slice r_i=t。各weight=e t+(q−1)t=tD=M−1。全rank q(M−1)=rD。
ceil r=qt+1：1 slice r_i=t+1、他q−1 slices r_i=t。t側はweight=tD+1=M、t+1側はweight=M+e−1≥M。全rank qM。
点を削除・追加することで全階数。例 q=7: X=(P⁶)^7, N=823543, D=43, t=2736, floor19152 affine rank823536, ceil19153 affine rank823543。

これはq≡1 mod6の無限等次元balanced・nonperfect族全階数の一般定理である。AOPの与えられたsplit法とBC確実域を組み合わせた明示的系で、他のq,異なる因子数,一般AOP例外分類には未適用。