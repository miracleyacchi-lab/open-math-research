# 混合次元のpartial spread + Fourier couple（4種類の厳密臨界閉鎖）

結論：ベクトル次元が4をc個、2を2^m−2−3c個（m≥4、c=1,2,3,4）のSegreに対して、真の親Jacobianの座標＋Walshアンカー構成、m≥5での一様残余cone dimensionと既約対称性を得る。m=4ではc=1..4の全格式・全セカントを実際に閉鎖した（独立整数Bareiss replay）。任意mの全臨界、文献優先権、AOP全予想、Lean検証は主張しない。

## 1. 固定部分空間のcoarsening

E=F₂^m、4次元部分空間O⊂Eを選ぶ。Oに2-spread（0以外が分割される5個の2次元平面）を取る。一つの具体表示は4-bit整数で W_1={0,1,2,3}, W_2={0,4,8,12}, W_3={0,5,10,15}, W_4={0,7,9,14}, W_5={0,6,11,13}。c個の平面を取って各々を4次元テンソル因子の4個の座標添字とし、残りの各非零方向を1個の2次元因子にする。但し非coarsened平面中のh≠0を一つ除く。

各因子の添字は加法群F₂²またはF₂。全添字の積をG=F₂^K（K=2^m−2−c）とし、ambientはN=2^K、affine接空間最大dim D=1+3c+(2^m−2−3c)=2^m−1。H:G→Eは元の平面への2-bit基底像又は一列ずつの方向像の和。Feature集合F⊂Gは0と各単一因子ブロックの全非零添字（1-bit changeだけでなく4次元factor内の任意の変更）。H|FはE\{h}への全単射。

m=4で各cのHとLを次の固定列で指定できる（整数はbit-vector）。各行の前2c列は連続した2列ごとのブロック、後ろは単独列。いずれもL Hᵀ=0、L|F:E\{h}への全単射。配布JSONにはこのままの入力があり実係数で検査される。

- c=1,h=8: H=(1,2,4,5,6,7,9,10,11,12,13,14,15), L=(1,2,7,13,6,4,9,10,11,12,5,14,15).
- c=2,h=5: H=(1,2,4,8,6,7,9,10,11,13,14,15), L=(1,2,4,8,6,11,9,15,7,14,13,10).
- c=3,h=9: H=(1,2,4,8,5,10,6,7,11,13,14), L=(2,1,8,4,10,5,6,14,11,13,7).
- c=4,h=13: H=(1,2,4,8,5,10,9,14,6,11), L=(2,1,8,4,10,5,14,9,11,6).

任意m>4ではO内のこの列に加え、E\Oの全ての非零ベクトルをH,Lに同じ順で追加する。これらは1次元featureブロック。F₂でΣ_{v∈E} vvᵀ=0（m≥3、非零成分個数2^{m−1},2^{m−2}が偶数）、Σ_{v∈O} vvᵀ=0なので追加分も0。従ってL Hᵀ=0が保たれ、H|F,L|Fの全単射も保たれる。これは有限形式の計算的外挿でなく明示的全m構成である。

## 2. 座標点と位相点の実接空間rank

H全射、K_H=kerH（M=2^{K−m}個）。K_Hの各wordを、正確な各因子のcoordinate basis vectorを取ったpure pointとする。各full tangentはwordにFを足した座標basis。H|F単射からこれらが互いに素で、E\{h}syndromeの全行を覆う。従ってこの真の親接空間のrankは D M = N−M、残る物理行はA=H⁻¹(h)の一coset。

Q=G/row(H)はM個の文字類。Lはrow(H)を消してL̄:Q→E全射。周波数代表v∈Gに対し、各因子の実成分がその添字x_i上で(-1)^{v_i·x_i}であるpure pointを取る（2-bit factorでは4成分の真のWalsh文字）。各因子の文字はbasisを成すので、その全tangentは正確にv+Fの文字で張られる。Aの文字restrictionsはQ類が異なれば独立（Walsh直交性）。

S_0=ker L̄の代表すべて（M/2^m個）をこの位相点として足す。L|FがE\{h}への全単射だから各Q類v̄ with L̄(v̄)≠h は一意にS_0+Fに属する。従って位相点からD M/2^mの新しい独立方向が得られる。この**同じ親**の新しい旧rankは N−M/2^m、点数 s0=M+M/2^m。残りS=M/2^m=2^{K−2m}次元は、A上のQ文字のうちL̄(v̄)=hのモードE_rのみ。各行は全親からの真の射影であり、個別の自由な別Jacobianではない。

## 3. uniform m≥5の残余coneの次元D

rowH非零のblock Hamming最小重みは2^{m−1}−1−c≥11（元全直線の重みは2^{m−1}、h除去で可1減、各coarsened平面では2本が非零→1ブロックとなる場合各1減）。従ってblock weight2,3のaでL(a)=hなら、各Q類で唯一最小重み代表。同じQ類の別の重み≤3と距離≤6で矛盾するため。Fourier factor chartの変数は4次元factorなら3非radial、binaryなら1であり、指数ベクトルをe(a)とする（各blockの非零character valueに該当する変数一つ）。射影多項式は P_{ā} = Σ_{b∈row(H)} ± z^{a+b}。z_i=τで最低重みを取ったlog-Jacobianの行は極限で符号×(1,e(a))。

Lは全feature labels E\{0,h} を一対一に表す。E/⟨h⟩の非零方向gごとu,u+hのpair。両者が同じ4次元factorの平面に入れば差hも入るが、hは全coarsened平面外なのであり得ない。従って全pairは物理的に別factorを使ったweight2。exponent全てにaffine関係Σc_i e(a)_i=bが成り立つと仮定すれば、それぞれc_{g,0}+c_{g,1}=b。

coarsened平面の全方向はE/⟨h⟩のO像T（次元3）に含まれる。m≥5ならquotient次元m−1≥4なのでTはproper。任意g∈T\{0}にはv∉Tを取ってg+v∉T。任意g∉Tにはt∈T\{0}を取ってg+t∉T。従って任意gはTと高々1方向で交わるquotient line triple g_1+g_2+g_3=0に含まれる。その三pairから1要素ずつを選ぶ8通りのうちsyndrome hの4通りは全て**物理的に別の因子**を使う（O内の方向高々1）。したがってbinaryのparity比較により各pairの差は零。全c_i=b/2となりtriple式からb=0、c_i=0。exponentsは全affine空間を張る。D個のaffine independent rowsを選び、τ→0の規格化log-Jacobian determinantが非零極限を持つことから、元点一つの射影tangent最大dim Dを実達成。射影cone dimensionもDである。

残余R (S次元) の有限Heisenberg作用：K_Hの物理translationはSegre因子内の基底置換、ker L̄の位相modulationは各factorの対角文字変換。埋める前の座標spanとphase mode-spanがこれらで不変なので射影にも降りる。異なる残るQ類はtranslation固有文字が異なり、phase shiftで一つのL̄-fiber上に推移的。従ってRは既約module。射影されたcone closureも既約・不変。Blomenhofer–Casarotti Thm1.1（https://arxiv.org/pdf/2312.12335）より追加rの物理点に対し、r≤S/D−Dなら接空間独立、r≥S/D+Dなら充満。実元の親には旧rank＋このrankを足せる。この境界は全mで証明したが、近臨界±Dの残りは一般には未証明。m=4への次の証明はこのgeneric tangent dimension lemmaに依存しない。

## 4. m=4の全4形式の固定臨界証明書

旧s0=M+M/16、旧rank=N−M/16は§2の明示証明。残余文字行数S=M/16。3ケースでは1以下の追加点だけで片側が完了。配布JSONは全追加pointごとに全因子の整数成分(1,z_i)または(1,z_{i,1},z_{i,2},z_{i,3})を持ち、実物理factor共有を保つ。radialと各軸の非零座標方向のD列を reconstructして、A上の物理512以下の行を残りE_r文字のWalsh和へ移す。GF101でも全Walsh直交性が有効（2冪がunit）なので、残余minorが非零なら旧rank+真増分。元の整数親Jacobianのrank mod101は標数0のrank下界。この接続は元の巨大minorを作る必要なし。

| c | vector dims | N,D | s0 | S | floor / ceil | parent rank floor / ceil | quotient det mod101 |
|---|---|---:|---:|---:|---|---|---|
|1|4, 11 copies2|8192,15|544|32|546,547|8190,8192|3,60|
|2|4,4,8 copies2|4096,15|272|16|273,274|4095,4096|51,84|
|3|4,4,4,5 copies2|2048,15|136|8|136,137|2040,2048|1(empty),98|
|4|4,4,4,4,2,2|1024,15|68|4|68,69|1020,1024|1(empty),10|

すべてfixed indicesのminorを整数Bareissで別途確認済み。有効なfloorの全独立とceilの全充満から、点削除・追加で全セカント不欠損を得る。有限4形式は計算的予測ではなく正の厳密な証明書である（Leanではない）。先行論文が各形式を既に閉じている可能性は別途精査し、未解決な新定理の初出とは断言しない。

`python3 verify_mixed_spread.py mixed_spread.json`。先の `verify_certificates.py`（物理Jacobian verifierの整数Bareiss関数）に依存。実入力はH,L、各factor dimension、固定点、固定minorの0始まりindex。ランダム生成器・pivot探索を再検査器は使わない。AOP全域や旧H3に関する変更なし。
