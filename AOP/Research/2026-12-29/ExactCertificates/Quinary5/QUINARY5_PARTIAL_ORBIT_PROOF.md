# 最後のVandermonde orbitの丸め：kernel直和補題とquinary 1-prototype実証

これは旧prime Fourier証明の構造改善。任意の有限groupの射影rankを親physical pointsへ正確に接続し、full orbitの整数倍だけでなく最後一つ抜きのcritical rankを判定する。q=5で実全rank成功。一般q≡5 mod6,m2に対する条件付き帰着も示すが、残余sector条件の一般証明は未達。

## 1. Partial translation orbit lemma
旧真接空間和を割った残余の直和R=⊕_{τ=1}^r R_τを持ち、r個のfactorwise automorphisms T_a (a=0,...,r−1)が各R_τ上でscalar ξ_τ^aとして働く（ξ_τは互いに異なる非零scalar）。同じ実prototype pのD次元接空間Tを固定し、その真射影J_τ:T→R_τを使う。physical translates T_a pの接空間はT_a(T)だから、r個の点からの線形mapは
 (x_a)_a ↦ (J_τ(Σ_a ξ_τ^a x_a))_τ.
Vandermonde行列が可逆ゆえfull orbitのimageは⊕im J_τ。full orbitのkernelはVandermonde変換先でy_τ∈ker J_τの直和。最後a=r−1の点を除いたpartial orbitのkernelは追加条件 x_{r−1}=Σ_τ c_τ y_τ=0（Lagrange最高次係数 c_τ=∏_{η≠τ}(ξ_τ−ξ_η)⁻¹ は全て非零）を満たすもの。ゆえに各ker J_τがT内で直和（全体に独立）ならpartial orbitはinjective。逆にkernel subspacesの直和性が破れれば非零加重和ゼロが存在しpartial orbitも非injective。特に各J_τがsurjective、dim R_τ=D−1、r≤D、r個の1次元kernel linesが独立なら r−1点全(r−1)D列独立、r点充満。r点は全て一つの真prototypeから物理translationしたもの。同じy_τを別sectorの架空点で置換していない。

## 2. (P⁴)^5 実証
前のQUINARY5 prime Fourier証明の旧145点rank3045、残余80次元をそのまま使う。H=L=[(1,t)]_{t∈F5}、q=5,D=21,h=(0,1)。固定Fourier syndrome H̄(v)=τh (τ=1..4)ごとに全4物理coset σ=1..4をstackしR_τのdimは4·5=20。物理translation t_a=a Hᵀh はker Hに属し、R_τ上でroot of unityのτa乗のscalar。GF11 ω=3で検証。

ひとつの固定実physical prototypeは
```
[[1,4,8,4,3],[1,8,1,5,7],[1,5,6,7,8],[1,9,5,6,8],[1,2,4,7,4]]
```
各τのstacked J_τの20×20固定minor det (6,1,6,5) mod11。全4 one-dim kernelの固定literal vectorsを実際にJ_τとの積0で確認、その4×4 minor det=8 mod11。§1から同じprototypeの3 translationsは63列独立、4 translationsは80残余充満。さらに直接physical translationした各factorの成分を最初成分1へ再正規化し、従来のexact FFTと直接character sum両方で全80×84 entryを照合、独立消去を実行。63/80固定minor det=10/6 mod11。原整数親へlift。floor148 rank3108、ceil149 rank3125は1 prototypeのpartial/full orbitだけで証明できる。

## 3. 一般q≡5 mod6,m=2への条件付き exact帰着
prime q≡5 mod6, q≥5。前のH=L self-orthogonalアンカー後、D=q²−q+1、各(σ,τ) sector dim B=q^{q−4}、総残余(q−1)^2 B。q⁶≡1 mod D、q−4≡1 mod6なのでB≡q mod D。t=(B−q)/D。
仮にt prototypeの各(q−1)^2 physical Vandermonde gridsで各個別sectorがtDの真rankを達成したとする（全sector同時openとgrid分離の以前の補題）。これで各sectorはq次元残る。各τに対しσ全q−1個をまとめるとR_τのdim=q(q−1)=D−1。旧grid和はsectorの直和として不変であり、次のT_a=a Hᵀh 物理translationはこのquotient上でτaのscalar。
新1 prototypeの各J_τへの射影がsurjective、かつker J_τ (1D) がq−1個独立であれば、§1によりq−2 translationsがindependent、q−1 translationsが充満。残余総dim=(q−1)^2q=(q−1)D−(q−1)、従って最後のq−2/q−1はexact floor/ceil（0<q−1<D）。これに前段独立点数を加えれば元親の完全critical rankを閉じる。

q=5ではt=0で全条件を§2のexact実証で達成した。他qではt prototypeの個別sector critical floor rankの証明、および最後のkernel line independenceは未証明。これは条件付き構造帰着であり、今後の一般探索を区別する。前のBC境界だけでtのrankを主張してはならない。

## 4. 再現
前回の `verify_quinary5.py` と同じdirで
```
python3 verify_quinary5_partial_orbit.py quinary5_partial_orbit.json
```
前回setup由来、fixed literal point、全τ minor、kernel vector、物理translated factors、二親minor、実ログを保持。SHA:
```
6cd745b49ffd8511205f7648e9c157f7b140b63a628707217dd52a40a7edbccc  verify_quinary5_partial_orbit.py
55b0e35fcdbe22e7492ea5241b85b70ab43d27c3193498da98b4e2e48eea493d  quinary5_partial_orbit.json
9f5960cb27629c584521758514e51d832e6823175ccb95953c3e55d82dfd70a0  quinary5_partial_orbit.log
```
Lean/H3作業なし、全AOPや優先権主張なし。