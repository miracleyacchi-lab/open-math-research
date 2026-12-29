# 9次元因子を含む ternary mixed AOP family

**定理:** Segre `P^8 × (P²)^8` は全階数のsecantについて期待次元。同じ残余の理論がm≥3の混合族 `P^8 × (P²)^((3^m−11)/2)` に一様に適用でき、m≥4で残余の射影coneは元と同じ接空間次元D=3^m−2かつ既約moduleとなる。後者によりBC境界の真の元への再接続が得られるが、m≥4のcritical floor/ceil全閉鎖は主張しない。既存文献の優先権、全AOP、Lean確認は未主張。

## 1. Mixed factorを保つ二重チェック

E=F₃^m、O=span(e₁,e₂,e₃)⊂E、h=e₃、W=span(e₁,e₂)⊂O。G=F₃^k、k=(3^m−7)/2。因子を1個のalphabet W≅F₃²（9次元ベクトル空間）と、(3^m−11)/2個のalphabet F₃（3次元ベクトル空間）とする。従ってN=3^k、D=1+8+2(3^m−11)/2=3^m−2。F⊂Gを零と、ただ1つのfactor blockで非零である全ラベルの集合とする。|F|=D。

m=3のH,L列（列リスト、各列は縦ベクトル）を次のように固定する。最初の2列が同じphysical 9-factor内のtrit、他8列はsingleton physical 3-factor。
```
H = (100,010,011,012,101,102,111,112,121,122)
L = (200,020,011,012,101,102,222,221,212,211)
```
m>3ではOに含まれない全projective lineの先頭非零1の代表を両方へ同じ順に追加する。H|FおよびL|FはいずれもE\{h,−h}への全単射：4本のW内直線は一つの2-trit blockの8非零ラベル、残存直線はsingletonの±非零ラベル、零は零である。

H L^T=0をm=3の場合固定小行列で確認できる。追加列の和Σvvᵀ=0は、全正規化代表のsumが0であるという既出ternary補題をEとOに適用して差を取れば従う。従って全mで成立する。さらにL=HM、Mはあらゆるblockを保つ対角行列で、最初2列は−1、次4列+1、次4列−1、追加は+1。M²=IかつLM=H。H,Lは全射。

## 2. アンカーの真の物理配置

K=ker H、Q=G/row(H)、T=|K|=3^{k−m}。座標点e_x (x∈K) の接空間支持はx+F。H|Fの単射から互いに素で、syndrome ±h以外の行について全体を覆う。旧rankはTD=N−2T、残る物理二cosetはA_±=H⁻¹(±h)で各T行。

位相点の実physical factorは文字ベクトル (ω^{a_i·x_i})_{x_i∈factor alphabet}（ωは位数3の根）。9-factorには9×9 character tableの基底が存在し、そこを変化させる全接空間微分はa+Fで添字された文字を張る。3-factorも同じ。Q文字modeごとに二cosetの振幅空間は2次元。L̄:Q→EがHLᵀ=0により well-defined。Lは全射なので各fiberはT/3^m個。L̄|FはE\{±h}と全単射。各v∈ker L̄から位相点a_vとa_v+Hᵀλ（λ·h=1）を置く。a_v+Fのmode集合は互いに素で、L̄ syndrome ±h以外全てを覆う。二点の振幅行列は非零行列因子を除き[[1,ω],[1,ω²]]で可逆。したがってs₀=T+2T/3^m点の接空間は独立、rank Ds₀=N−S、残余S=4·3^{k−2m}。残余射影は正確に元のこの接空間和を核とする。

## 3. m=3を完全に閉じる

N=59049、k=10、D=25、T=2187、s₀=2349、rank=58725、S=324。floor(N/D)=2361、ceil(N/D)=2362。従って新しく12点の300列が独立、および13点の325列が残余全324次元を張ることを示せばよい。

GF7のω=2を使う。Hの最初3列は可逆。残る7自由trit yを固定し、A_σの全座標をx_σ(y)=(H_P⁻¹(σ−H_F y),y)とする。各Qモードは最初3座標が0の一意の代表vを持つ。L̄(v)=±hの162モード×物理二cosetの324行からなる**真の残余射影**は
```
Π(f)[σ,v] = Σ_{y∈F₃^7} ω^(v_F·y) f(x_σ(y)).
```
プラス符号は本来の周波数を反転させるが、対象二syndromeは符号反転で不変。既存アンカーはこの核を正確に張る。

新13点は各physical factorに(1,z₁,...,z_{d−1})のリテラル整数係数を置く（JSON）。9-factorの添字は3x₀+x₁。真のradial値と各factorの基底方向の微分を合わせると25列。固定minorの検証結果：12点の300列から取る300×300 minor det=2 mod7、13点から取る324×324 minor det=6 mod7。全直接文字積DFTで全324×325要素を別途独立計算しFFTと照合、独立選択消去で両detを再計算し一致。NumPy整数演算のみ。旧アンカーと新点は同一の親の実物理行列の配置である。

GF7の各元を整数代表に持ち上げると各物理factor成分は非零ベクトルのまま。元整数行列の同じrankのminorが7で非零なので標数0のrank下界も成立。このliftは巨大元Jacobianの数値生成を不要とし、射影自体を整数DFTにliftする必要もない。よってfloorのrank=58725+300=59025、ceilのrank=58725+324=59049。期待上限と一致。floor以下は当該独立な点集合の部分集合、ceil以上は充満済み点の保持によりTerraciniで全secant非欠損性。

## 4. m≥4の構造補題と物理臨界への接続

旧残余Rは(σ,v̄)（σ∈{±h}, L̄(v̄)∈{±h}）のcharacter basisを持つ。旧定理と同じくker Hの物理translationおよびrow(H)のphase modulationが同時1次元固有空間を区別する。ker Lのphase modulationは各固定σ,τ=L̄(v̄)で推移的。Mは各physical factor alphabet内の可逆線形写像なのでpermutation実行可能。全factor Fourier変換とMの合成は (σ,τ)→(τ,−σ) のsector回転。これが全4 sectorに推移的であり、Rはこれらのproduct Segre automorphism群で既約。Rの直交補、すなわち真の旧接空間和も不変で、直交射影が作用と可換。したがって射影されたSegre coneの閉包Y_Rは不変。

dimY_R=Dを以下で示す。元full projective pointを各factorのFourier基底で正規化し、各非零block labelに変数を1個（9-factorでは8個）割当てる。各周波数mode v̄の射影座標は、そのQ類に属するaのsquare-free block monomial z^aに非零ω位相係数がつく有限和。任意非零row(H)ベクトルのblock weightは少なくとも3^{m−1}−1−3≥23：除いた1直線と4直線の1blockへの合併による最大3の減少だけ。したがってweight≤3のaは同一Q類で唯一の最低重み代表。

E/⟨h⟩の各正規化方向gにはL-feature label ±(g+t h) (t∈F₃)がある。O/⟨h⟩=T₀ではW∼O/⟨h⟩を代表に選ぶのでt=0が9-factor label、それ以外はsingleton。O外のgは全てsingleton。各gでt≠sの2 label (+g+t h, −g−s h) は異なるfactorであり、weight2、L-image非零h倍の許容exponent。これらのexponent上の任意affine式Σ c_{g,t,ε} e_{g,t,ε}=bから、3シフトの比較によってc_{g,t,+}=c_{g,+}、c_{g,t,−}=c_{g,−}およびc_{g,+}+c_{g,−}=bを得る。

次に非共線u,v∈E/⟨h⟩で、u,v,u+vの3 projective方向のうち高々1つがT₀に入る場合のtripleを使う。3 labelは異なるfactor（W labelは高々1）でL-imageを±hにできる。よって符号付き三方向の式、および全符号反転した式を足せば3b=2b、b=0。こうしたpairはm≥4で存在する（非零u∈T₀とv∉T₀）。奇関数φ(u)=c_{g,ε}について同じ許容三方向のときφ(u+v)=φ(u)+φ(v)。

任意u≠0について、u∈T₀ならv∉T₀、u∉T₀なら非零v∈T₀を選ぶ。u,vは非共線。三組(u,v),(u,u+v),(−u,v)の各方向tripleにおいてT₀に含まれる方向は高々1。したがってφ(2u+v)=2φ(u)+φ(v)=−φ(u)+φ(v)、標数0からφ(u)=0。全c=0ゆえ許容weight2/3の全指数はaffinely span。D個の独立exponentの各一意最低重みmonomialを選び、全変数をτにしたradial/log-derivative matrixの各行をτ^weightで割ると、τ→0の極限は非零scalar倍の(1,e(a))で可逆。これは真の同一physical pointの接空間で、τ≠0のlog方向は通常微分の非零倍。よってgeneric射影接空間rankD、dim cone D。

この既約module Rとdim Dの不変cone Y_Rに[Blomenhofer–Casarotti Thm 1.1](https://arxiv.org/abs/2312.12335)を適用すると、r≤S/D−Dなら残余r接空間が独立、r≥S/D+DならRを充満する。一般Y_R接空間は元Segreの一般点の接空間projectionであるから、そのopen rank条件を元のr physical pointsにpull backする。旧点の真の接空間和がkerΠを張るので、同一親のs₀+r点が期待rankを達成する。m≥4の残る±D程度のcritical intervalは未解決。

## 5. 再現

```
python3 verify_ternary_mixed9.py ternary_mixed9_certificate.json
python3 verify_ternary_mixed9_direct.py ternary_mixed9_certificate.json
```
固定リテラルポイント・minor行/列・pivot値、生成コード、独立DFT/消去、実ログを同梱。元の59049行密行列を生成しない。SHA256 list:
```
718c056b4e1878a509ceaa5b8ee3ab5d828a4782efbee161dbf56bee80ebaa39  verify_ternary_mixed9.py
bc9c2d1c7c4a36005e15c9004da6f97b59a94d64da269186a37e3fa12bf48067  verify_ternary_mixed9_direct.py
6b536504ffcfcececf17dc163ffb521000106cddfdc6abf98ab315de46bcae6f  ternary_mixed9_generate.py
7536c94f45ab3c0054992a332fa4374fd91d4efd7541e1956667ae7ec4659e4c  ternary_mixed9_certificate.json
58df48a98d2a0f3c83b9ca5e64c1c9e75384c3561f08491890882266edca91c5  ternary_mixed9.log
```
