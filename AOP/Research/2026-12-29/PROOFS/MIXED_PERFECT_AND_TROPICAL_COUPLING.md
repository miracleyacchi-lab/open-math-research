# 正確なmixed perfect liftingとFourier商のtropical実接空間証明書

## 1. 非等次元の完全葉を、任意の既知Yの非欠損点から作る

Yは標数0のSegre円錐、ambient M_Y、tangent D_Y。一般t点の接空間が独立とする。n≥2が M_Y=t(D_Y+n−1) を満たすなら、X=Y×P^{n−1}はperfectで全セカントが非欠損。

証明：新因子のbasis e_1,…,e_n に分け、各sliceにt full ownersを置く。各sliceの真の接空間は、自分のt個のY tangentsと、他(n−1)t個のY純点radial線を含む。そのt tangentsが独立で、quotientを一般(n−1)t pure vectorsで埋められる（Y coneがambientを張る、既知t tangentsを固定してpoint conditionsを順に追加）。全スライスのminorは共通Y物理parameterからの同一subset上の非零多項式なので有限積で同時成立。各slice独立、全n t点で親ambient nM_Yを埋め、対応期待数 n t(D_Y+n−1) と一致。点削除・追加で全rank。

特にY=(P¹)^k、k≥5をCGG定理（https://arxiv.org/abs/0809.1701）による既知完全幅とし、整数1≤r≤k、n=2^r−k≥2、t=2^{k−r}を選べば条件を満たす。混合format vector dims (n,2,...,2) はperfectで全rank。nの2冪性不要。例k=5,r=3,n=3、k=6,r=4,n=10、k=10,r=5,n=22。この結論はAOP同符号分割とCGGの直接組合せで文献上の優先権を主張しない。

## 2. Fourier射影された真の積点の、tropical証明書の健全性

[FOURIER_RESIDUAL_INVARIANT.md]のように、固定射影Πを施したSegre coneを考える。射影座標をmulti-affineチャートで展開する：

P_α(z)=Σ_{a∈S_α} c_{α,a} z^a （全c非零、S_αは有限0/1 exponent集合）。

元親の実多項式なので、別々の係数点を仮定しない。r個のfull pointsを z_{j,i}=τ^{w_{j,i}}（τ≠0、整数w_{j,i}、負も可）とし、full tangentの各radial値・log微分列にτ^{u_j}を掛ける（u_j整数、非零column rescaleでrank不変）。ℓ_j(a)=u_j+w_j·a。各行αをτの最小指数で割り、τ→0を取る。

ある行集合A_1,...,A_rが互いに素で、各α∈A_jについて「全候補 pairs (j',a∈S_α) の中で唯一の最小が(j,a_α)」と仮定。この場合、その行の極限はjブロックにのみ c_{α,a_α}(1,a_α) を持ち、他は0。したがって各jのexponentベクトルがaffine独立なら合計Σ_j|A_j|行が独立。実際各jから対応する正方minorの列を選ぶと、有限極限detは非零のblock productとなる。従って元の同一τで親の実接空間rank下界を得る。全行を使わなくても下界証明になる。τ^wは実dense factor chartの一つの具体配置であり、radialを重複独立に数えていない。初期射影のkerが既受理の親接空間和なら、rank増分はこの下界をそのまま足す。

これは単項式トーリックSecantのtropical勝者証明を、各残余座標が多数actual monomialの和になるFourier商へ一般化した実列の健全性。参考Draisma, *A tropical approach to secant dimensions* (https://arxiv.org/abs/math/0605345)。一般のS_αについてこの勝者分割を必ず作れること、Lによる新しいmode族閉鎖、39因子の全critical frontierは未証明。
