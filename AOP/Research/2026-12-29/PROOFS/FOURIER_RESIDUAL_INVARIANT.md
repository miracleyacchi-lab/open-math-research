# 残余Fourier射影の全接空間次元と既約な対称性

状態：標数0の一様補題。前のbinary/ternary座標＋位相アンカー（SYMBOLIC_SEEDS.md、TERNARY12_PROOF.md）を受けた真の残余の構造を示す。任意階AOPまたは全mの臨界二点を証明したとはしない。BCの一般不欠損境界を元の親ではなくこの残余射影に適用できることまでを証明する。Lean実行なし。

## 1. 共通の射影座標

q=2または3。H,Lは既出の短縮チェック写像、G=F_q^k（binaryのk=2^m−2、ternaryのk=(3^m−3)/2）、K=ker H、Q=G/row(H)、hは除いた直線の非零代表とする。Lはrow(H)を消す。q=2ではm≥4、q=3ではm≥3とする。

座標および位相アンカーを置いた後の親の残余Rは、物理座標xがA_σ=H⁻¹(σ)（σ∈F_q^×h）上にあり、その各cosetで文字モードv̄∈QがL̄(v̄)∈F_q^×hに制限された線形空間。次元S=(q−1)^2 q^{k−2m}。元の既存点の全接空間和はRの直交補空間であり、単に同じ次元の別行列で置換しない。以下、座標からのFourier変換の基準は複素原始q乗根ω（q=2のとき−1）である。

新しい任意full pointを各因子のFourier基底で正規化し、係数を(1,z_{i,1})または(1,z_{i,1},z_{i,2})とする（元物理基底の全係数とは異なるが可逆な実factor change）。元積の物理文字展開は添字a∈Gについて係数z^a、ただしz^a=∏_{i:a_i≠0} z_{i,a_i}。残余座標は、各残余類ā∈Qとσに対し

P_{ā,σ}(z) = Σ_{b∈row(H)} c_{b,σ} z^{a+b}

の形（各c_{b,σ}は非零ω冪）。代表変更は無関係な非零scalar。これはA_σにcharacter restrictionした同一物理積を展開した式で、独立な象徴点を付け足していない。行の規約によりāの逆もあり得るがF_q^×hは符号反転で不変。

## 2. 接空間次元 D=1+k(q−1) の一様証明

Hの列はbinary直線代表全て−1本、またはternaryの正規化projective直線代表全て−1本。任意の非零row(H)元のHamming重みは少なくとも q^{m−1}−1（線形関数が全直線のうちq^{m−1}本で非零、1本を除外）。想定mでこれは7以上。従って重み2/3のaは同じQ類で唯一の最低重み代表であり、別の重み≤3のベクトルとの距離が≤6になるため、これらは全て異なる類に属する。

L(a)∈F_q^×h を満たすすべての重み2,3のaを選び、そのzero-one exponentベクトルe(a)∈{0,1}^{k(q−1)}を考える（各iの非零値a_iに対応する一変数の指数1）。これらがR^{k(q−1)}をaffinely spanすることを次で示す。

### Binary

H,L列集合は同じ全非零−{h}なので列を非零方向g∈F₂^m/⟨h⟩ごとにu,u+hのpairに分ける。affine式Σ c_i e(a)_i=bが全選択exponentで成立したと仮定。各pairは重み2・syndrome hなのでc_{g,0}+c_{g,1}=b。quotientの3方向g_1+g_2+g_3=0に対して、各pairから一列ずつ選んだ8通りのうち4通りはsyndrome h。対応する3ビットのparityは一定。4式の比較により各方向の差d_j=c_{g_j,1}−c_{g_j,0}は0となる。例えば偶parityならd_i+d_j=0が3組に成り立ち、奇parityは全ビット反転で同じ。全方向はどれかの3方向組に含まれるため、c_{g,0}=c_{g,1}=b/2。三列の許容点の式から3b/2=b、従ってb=0、c=0。これで全affine span。

### Ternary

h=e_m。Lの列を、quotientE/⟨h⟩の正規化projective方向gおよび3種類のt∈F₃により g+t h と表示する（LはHの列置換）。各列の非零値ε∈{+1,−1}は指数変数c_{g,t,ε}に対応する。affine式Σ c_i e(a)_i=bが全選択aで成り立つと仮定。

同じgのt≠sの二列に+1,−1を置くとsyndrome (t−s)h≠0、すなわちc_{g,t,+}+c_{g,s,−}=b。3選択肢があるので全plus相等c_{g,+}、全minus相等c_{g,−}、その和b。

quotient上の三つの相異なるprojective方向から、非零ベクトルu,v,wを取りu+v+w=0とする。表示は符号ε付きである。各列のhシフトtを選べば総syndromeを非零h倍にできるのでc_{g_u,ε_u}+c_{g_v,ε_v}+c_{g_w,ε_w}=b。符号全反転も許容され、3b−b=bからb=0。次にφ(u)=c_{g_u,ε_u}を非零quotientベクトル上に定めると奇関数。非共線u,vについて上の三式よりφ(u+v)=φ(u)+φ(v)。任意非零uに非共線vを取り、uとu+vにも適用すればφ(2u+v)=2φ(u)+φ(v)。一方2u=−u、−uとvは非共線なのでφ(2u+v)=−φ(u)+φ(v)。従って3φ(u)=0、実/複素上ではφ(u)=0。全c,b=0でall exponents affinely span。

### Leading log-Jacobian

D=1+k(q−1)個のaffinely independentなe(a)を上の有限集合から選べる。それぞれのQ類に固定σを取って射影座標P_{ā,σ}を選ぶ。z_{i,ε}=τ≠0とし、行をτ^{wt(a)}で割る。実radial値とe(a)対応の各方向のlog微分z_i∂_iにより作ったD×D物理接空間minorは、τ→0で行ごと非零scalar×(1,e(a))に収束する。最低重み代表が一意だから他項は高次、log微分は同じ最高比較を保つ。極限detは非零なので、実τで非零となる構成が存在。これは元点を一つ選ぶ共通配置の証明。Radialを重ね数えず、τ≠0なのでlog微分は実接空間方向の非零倍。従って射影されたSegre coneのgeneric tangent dimensionはDに等しい。射影による次元増加はないのでcone dimensionもD。画像のclosureをY_Rとすると、標数0で一般smooth点への微分はrankDで、その接空間は真の元接空間の像。

## 3. 親残余の既約性

Rの基底を各物理coset上の各v̄文字、すなわち(σ,v̄)で添字づける。係数体C。T_t (t∈ker H) は物理行xの平行移動、D_b (b∈ker L) は文字による点ごとの位相乗算。いずれもfactorwise Segre automorphismで、Rと元の旧接空間和を保つ。T_KはQの異なるv̄を固有文字で区別する。D_{row(H)}⊂D_{ker L}は物理syndrome σを固有文字で区別する。両作用は直交（commute）し、共通固有空間は上の各1次元の線。従ってこの群の任意の不変部分空間は基底線の一部の直和（有限群の文字射影を使うだけ）。D_{ker L} は各固定σと固定τ=L̄(v̄)について基底線に推移的。

Binaryではσ=τ=h以外がないため、Rは既約。Ternaryではσ,τ∈{h,−h}の4組がある。L=HPで、Pは列swapの置換行列、P²=1、LP=H。全因子で3点unitary DFTを施すambient変換FはSegre automorphismでF² f(x)=f(−x)。因子置換U_Pとの合成U_P Fはjoint sector (physical H syndrome σ, Fourier L syndrome τ)を(τ,−σ)に送る：まずFで物理L syndrome τ、次のFourier H syndrome−σに交換、次にPでHとLを入替える。この90°回転は4組に推移的。これもRを保つunitary actionで旧接空間和R^⊥を保つ。従ってこの作用を加えた群でRは既約なmoduleである。対応するprojectionはこれらの作用と可換なので、射影Segre cone Y_Rは不変・既約な閉アフィンcone。

## 4. 物理実点としての非欠損の帰結

[Blomenhofer–Casarotti, arXiv:2312.12335, Thm 1.1](https://arxiv.org/pdf/2312.12335) の不変既約module定理をR内のcone Y_Rに適用。dimR=S、dimY_R=D。integer r≤S/D−Dならr接空間が独立、r≥S/D+Dならgeneric rの和がR全体を張る。

これは元の親の点へ直接適用できる：各一般点のY_R接空間は元Segreの一般点からの実接空間projectionであり、一般r点のpullbackにも同じ非零rank-openがある。初期アンカー点の旧接空間和は厳密にker Π。従って同一物理親のrankは旧rank+min(S,rD)をそのr域で達成する。BCの仮定を数え上げただけの架空商ではなく、§2,3で実coneの次元と既約性を証明した。

残余のcritical floor/ceilの直近±Dは依然論証が必要。binaryの全非欠損自体はCGG既知。ternary全等次元ではAOP Thm5.2の親に対するnear-critical既知範囲が本境界より強い場合がある。今回の値は真の構造的射影coneについて、元証明を繰り返さず使用できる数学定理として区別する。全文献の優先権やLean kernel合格は主張しない。
