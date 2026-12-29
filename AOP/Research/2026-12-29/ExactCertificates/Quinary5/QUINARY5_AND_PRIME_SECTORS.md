# Prime alphabet q≥5：self-orthogonal harmonic anchorとfixed-sector定理

**完全有限結果：** (P⁴)^5 の全r-secantが期待次元。前のbinary,ternaryとは異なるprime alphabet 5の物理構成。AOP Thm5.2の直接適用はs≤145とs≥150を保証するが、ここでcritical floor148、ceil149を直接証明する（元定理の直接gapを埋める）。優先権・全AOP証明・Lean受理を主張しない。
一般prime q≥5,m≥3については同じ二重アンカー、真の固定sector射影coneの次元と既約性、BCによる残余rankを物理親へ戻すVandermonde構成を証明する。全q,mのcritical丸めは未解決。

## 1. 全prime q≥5,m≥2での二重アンカー

E=F_q^m、h=e_m、G=F_q^k、k=(q^m−q)/(q−1)。Hは全projective lineの先頭非零を1にした代表からhだけ除いたm×k行列。S= {0}∪{a e_i: a∈F_q^×, i=1..k} のH像はE\{a h:a≠0}への全単射。全factorのvector dimension q、N=q^k、D=1+(q−1)k=q^m−q+1。

**HHᵀ=0:** 先頭非零を固定した各stratumで、後ろに1以上の自由座標があれば全座標一次・二次積和が0になる：Σ_{t∈F_q}1=Σt=Σt²=0 (q≥5)であり、各自由変数を独立に全走査する。後ろ自由座標なしのstratumはh列のみ（この寄与はhhᵀ）。hを除けば全和0。LをHと同じにする（ternaryの列swapが不要）。

K=ker H、Q=G/row(H)、M=q^{k−m}。Kの物理座標点の接空間支持はx+S、互いに素で、H-syndromeが非零h倍でない全行を覆う。rank MD=N−(q−1)M。残余はq−1物理coset A_σ=H⁻¹(σh)、σ∈F_q^×、各M点。複素原始q乗根ζの実物理位相点は各factor `(ζ^{a_i x_i})_{x_i∈F_q}`。第i方向をq個の文字基底に変えることは真のfactor内微分であり、点の接空間はa+Sに対応する文字を張る。

HはQ上の全射H̄へ降り、H̄|Sは上の全単射。各v̄∈ker H̄ごとに、代表a_vと、a_v+d Hᵀh (d=0,...,q−2) のq−1物理位相点を置く。固定v̄+Sの各modeの物理coset振幅は、これらの位相点でdiag(nonzero)×Vandermonde `(ζ^{σ d})_{σ≠0,d=0..q−2}`。q−1異なる根のVandermondeなので全振幅空間を張る。v̄+Sは互いに素、H̄-syndromeが非零h倍でない全modeを覆う。したがって初期s₀=M+(q−1)M/q^m点の真の接空間和は独立、rank Ds₀=N−Rdim、Rdim=(q−1)^2 q^{k−2m}。各物理σ、周波数τ∈F_q^×を固定したR_{σ,τ} sectorの次元はB=q^{k−2m}、真残余Rは全(q−1)^2 sectorsの直和。

## 2. q=5,m=2 の完全exact証明

k=5，D=21,N=3125,M=125。H=(10,11,12,13,14)、L=H、h=(0,1)。s₀=145点（座標125+位相20）rank3045、Rdim=80。GF11の原始5乗根ω=3で検証。Hの最初2列は可逆で、各物理cosetは自由3-trit y∈F5³ (125点) から一意。Q各modeは最初2座標0の一意代表vを持ち、H̄(v)非零h倍の20個だけを残す。真の残余射影は
```
Π(f)[σ,v] = Σ_{y∈F5³} ω^{v_free·y} f(x_σ(y)).
```
正符号で周波数符号反転があっても残る集合は不変。前節旧spanは正確にkerΠ。これに四つの実整数physical factor tupleをリテラルで与え、各5次元factorの正規化(1,z₁,z₂,z₃,z₄)、radial＋20通常基底微分の21列をその同一点で評価。最初3点の63×63 minor det=7 mod11、4点の80×80 minor det=3 mod11。全80×84 entryを高速DFTと独立直接character sumの双方で計算し完全一致。固定pivot検証と独立modular determinant再検査も一致。従って元rank at floor148 =3045+63=3108, ceil149 =3045+80=3125。各物理位相成分を整数代表へliftすると元整数JacobianのGF11非零minorは標数0でも非零。巨大元Jacobianを生成する必要なし。Terracini、点削除・追加で全階数。

## 3. m≥3、各固定sectorが全接空間dim D

各sector R_{σ,τ} は、ker Hの物理translation とker Hの位相modulationで不変。translationの固有文字でQ mode全てを区別し、modulationはその固定τに属するmode全体を推移的に動かす。有限文字射影により任意不変subspaceは文字基底線の和、推移性からsectorは既約module。これらfactorwise変換はunitaryでありsectorへの直交射影と可換、射影されたSegre coneの閉包Y_{σ,τ}は不変irreducible cone。

dimY_{σ,τ}=Dを示す。各factorのFourier基底で最初係数を1とした物理full pointを使い、他の(q−1)係数を別変数にする。元積を文字展開するとa∈Gの係数はblock monomial z^a。sector射影の座標はaのQ類ごとに、その類の各代表のmonomialに非零ζ位相が付いた有限和。row(H)の任意非零ベクトルのHamming weightは少なくともq^{m−1}−1≥24（全projective line上の非零線形式の非零数はq^{m−1}、除いた一列分を差し引く）。従ってweight≤3のaはQ類で一意の最低重み代表。

以下、固定τ≠0のH(a)=τhを持つweight2/3 exponentがaffinely spanすることを証明。E/⟨h⟩の線形sectionを選び、全非零quotient vector uとt∈F_qからH-feature label u+t hを表示。各u,tは独自変数に対応（同じprojective lineの非零scalar倍は同じfactor内の異なるlabel）。affine式Σ c(u,t)e_{u,t}=bが許容exponent全てに成立とする。

- 対(u+t h,−u+(τ−t)h)は異なるprojective line（同じなら後者は正確に前者の負だがτ≠0）。従ってc(u,t)+c(−u,τ−t)=b。
- 非共線u,vを選べば、三方向u,v,−u−vが相異なるprojective directionなので、任意t,sについて許容3-weight tripleとなる：c(u,t)+c(v,s)+c(−u−v,τ−t−s)=b。t→t+δ、s→s−δとの差を取るとc(u,t+δ)−c(u,t)=c(v,s)−c(v,s−δ)。t,sの独立任意性から固定δの差はtに依らない。q周期を足し上げれば標数0でその定数差は0。quotient dim m−1≥2なので任意uに非共線vがあり、全c(u,t)=φ(u)はtに依らない。
- 以上からφ(u)+φ(−u)=b、非共線u,vのtripleと全符号反転tripleの比較により3b=2b、b=0。φは奇関数、tripleにより非共線u,vについてφ(u+v)=φ(u)+φ(v)。
- 任意u≠0に非共線vを選び、uとau+v (a=0,...,q−1)は全て非共線。反復してφ(qu+v)=qφ(u)+φ(v)、左辺はφ(v)。標数0ゆえφ(u)=0。従って全c=b=0。全exponentはaffinely span。

D個のaffine independent exponentを選び、それぞれのQ類の固定σの射影座標を使用。全変数を小さい非零scalar xとしradial/log微分matrixの各行をx^weightで割る。x→0で各行は非零位相scalar×(1,e(a))になりdet極限非零。他代表は厳密高重みゆえ消える。従って同一真の物理点のactual tangent projectionにrankDがある。画像coneのgeneric tangent dimensionもD。射影rankがDを超えないためdimY_{σ,τ}=D。

## 4. (q−1)^2 physical grid分離、全sector同時BC

H Hᵀ=0ゆえt_a=a Hᵀh とb_d=d Hᵀhはker Hの元。各prototypeからT_{t_a}D_{b_d}（a,d=0,...,q−2）の(q−1)^2個の実physical pointsを生成。これらのSegre automorphismはsector上でζ^{aτ+dσ}（sign規約依存だが非零rootの独立Vandermonde）のscalar。全(σ,τ)に対する(a,d)の作用行列は二VandermondeのKronecker積で可逆。したがって同一prototypeの全gridの射影接空間和は、そのprototypeの各sector接空間像の直和を正確に張る。この結論はprototypeから独立の架空点を各sectorに置かない。

各既約module R_{σ,τ}と不変cone Y_{σ,τ}にBlomenhofer–Casarotti Thm1.1 (https://arxiv.org/abs/2312.12335) を適用。B=q^{k−2m} 内でr≤B/D−Dならr接空間が独立、r≥B/D+Dなら充満。任意の一般射影点の接空間は元の一般full点の接空間像（標数0のgeneric微分）。各sectorの非空rank-openを共通r個physical prototypesの変数空間にpullbackし、有限積で全sector同時達成。grid分離により元のs=s₀+(q−1)^2r個の点は旧rank+(q−1)^2 min(B,rD)を達成する。下側点削除・上側点追加が可能。q≥5でσ τの値が異なるsectorを単一既約moduleと誤認せず、physical gridで実際に接続した。全critical floor/ceilは依然一般に未証明。

## 5. 固定ファイル再現
```
python3 verify_quinary5.py quinary5_certificate.json
```
固定4 physical points、minor行列添字、pivot、独立GF11検証・生成コード・実ログ同梱。SHA256:
```
1e840ae83953f57b3f8a8ebb66530dff3acc2903c6f43503cb42de2702087268  verify_quinary5.py
c4bef5830b4a804b807dab2f062e347e62aeeee1c97bc907f8e08d7fad16a8f8  generate_quinary5.py
f25fdc6598d309d2b607a4e1fadf164c4370cf2b6a025edc7acc201aea82f512  quinary5_certificate.json
8ac64865065e44cb4310a8b3f7ea5bb8bd31d22bc918feae4041e3a0894570cc  quinary5.log
```
