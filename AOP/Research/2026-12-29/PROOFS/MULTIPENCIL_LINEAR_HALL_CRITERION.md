# Shared multi-pencil exact criterion via linear Hall/Rado

Status: 骨格は無条件な線形射影補題。Segre critical closureは明示的Hall条件下での定理。各大因子の係数subspaceが必要Hall条件を満たすことは任意フォーマットで未証明。39 ternaryの各因子dim3には直接適用不能。全AOPやLean受理を主張しない。

## 1. 一般線形投影dominance
無限標数0体F、有限次元V、非零subspaces A_i⊂V^* (i=1..n)、dim A_i=u_i。r_i=u_i−1。線形形式を評価する有理写像
 P(V) → ∏_i P(A_i^*), [v] ↦ ([ev_v|A_i])
は一般点で定義される。必要十分条件は全非空J⊂{1..n}について
 dim Σ_{j∈J} A_j ≥ 1+Σ_{j∈J} r_j.
必要性：Jへの写像はP((Σ A_j)^*)を経由し、そのdimension dimΣA_j−1がtarget dimension Σr_jを下回ればdominantでない。

十分性：一般target λ_i∈P(A_i^*)をとる。B_i=kerλ_i⊂A_iは一般hyperplane。目標fiberはVのΣB_iのannihilatorの中で、全A_iについてev≠0となる点。線形Hall/Rado theoremで、quota r_i個ずつ全体で独立なベクトルをA_iから選べる。さらに任意固定jでquota r_jを1増やしても全subset条件成立。よってB_iを選ぶある配置でdimΣB_i=Σr_iかつA_j⊄ΣB_iを達成（jの追加独立ベクトルを使う）。これらはhyperplane product上の非空rank-open。有限個のjのopenは同時成立。従って一般λに対してΣB_iのannihilator上で各A_iを全て消す真部分空間を避けられ、求めるvが存在。一般targetにfiberがあるからdominant。標数0ではgeneric differential rankはΣr_i。

線形Hall/Radoを将来Leanで使う場合の小証明：quota b_iの任意subset Iの独立選択可能性に必要なのはdimΣ_{i∈I}A_i≥Σ_{i∈I}b_i。十分性はquota総和の帰納。非空proper subset Iで等号なら、その独立選択を先に行ってΣ_I A_i全体を張らせ、これでquotientした他subsetの条件はIとのunion不等式から従う。proper subset等号が無ければb_j>0から任意非零v∈A_jを1個選び、⟨v⟩でquotientしてb_jを1減らすと、jを含むsubsetは両辺高々1減少、含まないproper subsetは以前に整数slack≥1があったため条件保存。零quotaは除去してよい。

## 2. Segreへの接続
YはSegre、ambient dimension M、affine tangent dimension e、X=Y×P^{n−1}, D=e+n−1。M=tD+u（整数t≥1,u≥2）、nu<D、かつYのt単独一般接空間独立を仮定する。floor(nM/D)=nt、ceil=nt+1。

n個座標sliceに各t一般Y点を置く。slice iの旧接空間和 C_i は own t full tangents と other (n−1)t simple lines。一般dim=tD=M−u（独立接空間・pure点商生成・全slice共通open）。従ってfloorの実親接空間和は期待rank ntD。R_i=C_i^⊥⊂V_Y^* はu次元multilinear sectionsの空間。

1個のmixed point p⊗(1,...,1)を加える。最後のfactor微分により各sliceにp lineを追加、generic pで残る各slice商 V_Y/(C_i+⟨p⟩) はdim u−1。さらに同じ一つのT_pYが全sliceへdiagonally供給される。各R_i基底a_{i,0},...,a_{i,u−1}を用い、a_{i,0}(p)≠0のchartで
 f_{i,j}=a_{i,j}(p)/a_{i,0}(p)
とするとdf_{i,j}の行は、非零scalar倍を除いてa_{i,j}−f_{i,j}a_{i,0}をT_pYへ評価したもの。これらはC_i+⟨p⟩の正確なannihilator基底だから、全slice商へのshared tangent map rankはjoint rational map F:Y→(P^{u−1})^n のdifferential rankと一致。

Yのある1 physical factor Wを選び、その他 factor variablesをgeneric affine chartの関数体F₀に置く。各R_iのmultilinear sectionsを、W上の線形形式係数subspace A_i⊂W^*⊗F₀へ写す。この制限がdim A_i=uを保ち、全非空Jについて
 dim Σ_{i∈J} A_i ≥ |J|(u−1)+1
を満たすと仮定する。§1の線形射影dominanceをF₀上に適用すると、joint ratio mapのW方向だけでrank n(u−1)の非零minorがある。元の全物理変数の関数体でも同じminorは非零なので、同一generic pでshared tangentが全slice商を張る。ceil=nt+1でambient全体を充満し、floor以下の点削除およびceil以上の点追加で全rank非欠損。

この十分条件は一つの大physical factor Wの次元≥n(u−1)+1を要求する。単に各R_iが個別dominantだけではjoint rankを結論できないので、全subsetのHall条件が本質。条件を物理factor係数制限でチェックすることは有限minorの明示型へ落ちる（symbolic polynomial又はGF非零liftとして）。任意の小factorのみからなるresidual、または同じu大でもHall未証明の領域には追加解析が必要。H3のLeanは停止したまま。