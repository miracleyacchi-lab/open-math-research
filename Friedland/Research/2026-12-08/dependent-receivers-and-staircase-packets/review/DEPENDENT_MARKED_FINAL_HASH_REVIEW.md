# Dependent marked columns: 最終 hash 独立レビュー

日付: 2026-12-08 JST。担当: literature agent。作成者 uniform_proof から主原稿の最終 hash と凍結を確認し、同一 bytes を読み取った。原稿・repository は変更していない。

## 対象と結論

- 原稿: `/workspace/scratch/811277683bbe/dependent_marked_continuation/PROOF.md`
- SHA-256: `1cc899ed7bbe1113495752bbd4b002c856eec0aa8eed1ee3d060b4799e128806`
- bytes: 15829。
- 結論: **記述された仮定の下で、主定理の記号的証明に数学的な欠落を認めない。** §6 の原 square への帰結は明示された配分不等式と retained pair theorem を仮定する条件付き帰結である。

確認した主張は、複素数体上で

\[
m=2s+3,\quad s\ge0,\quad t=3s+3,
\qquad f_3(m,m,t,E)=[3(s+2)-3E]_+\quad(E\ge0)
\]

という exact generic conormal dimension である。f₃ は actual full tangents t 本と actual first-only arms E 本の元の線形条件に対する値であり、自由に選べる抽象 normal planes の値へ置き換えていない。s≥1 では t−m=s>0 で、第三因子の marked columns は実際に依存している。

## 1. Relation-space elimination の両方向

P=span(xᵢ⊗yᵢ)、L=P⊥ とし、full-rank Z:Cᵗ→C の kernel を R とする。第三腕の条件は F(C)⊂L、残る二腕の条件は F(zᵢ)∈Nᵢ である。tuple (Gᵢ) は Hom(Cᵗ,L) の元なので、Z を通じて F:C→L へ一意に降りる必要十分条件は R 上で零となること、すなわち ΣλᵢGᵢ=0 である。従って §1 の kernel identification は単なる次元比較でなく実際の同型であり、Δ_R の最大 rank を仮定していない。

external arm (y,z) は Zβ=z となる lift β に対し Σβᵢ ev_y(Gᵢ)=0。lift の差は R に属すので、この actual evaluation は lift に依存しない。external conditions を任意の linear functionals に置き換える自由度は導入されていない。

generic pair dimension formula は、(A/Cxᵢ)⊗(B/Cyᵢ) に射影した他の t−1 個の products の独立性から得られる。t−1≤(d−1)(b−1) の仮定と coordinate rank-one witness はこの用途に十分であり、全 labels の有限個の dimension-opens を同時に取れる。

## 2. Three-normal span の actual witness

dim A=3、t=b+s、b≥2s+3 とする。指定三 labels の xᵢ=eᵢ、初めの b 個の yⱼ=fⱼ、追加 s 個の pairs の support を相異なる二列へ分ける witness は、必要な pair rank b+s を与える。L₀=⊕xⱼ⊥ の次元は 2b、追加 equations λₗ は disjoint supports と nonzero coefficients により独立である。

指定三つの Nᵢ⁰ の各列は C(eᵢ×xⱼ) で、dimension b−1。各 λₗ の restriction は各 Nᵢ⁰ 上で非零かつ相異なる supports を持つため、Nᵢ=Nᵢ⁰∩L の dimension は h=b−s−1 となる。

annihilator argument の係数も直接確認した。reserved columns x=(1,2,3), x′=(2,3,1) に対して e·(eᵢ×x) は (−1,2,−1)、e·(eᵢ×x′) は (2,−1,−1)。列間の cross-product relation を適用すると二行は

\[
(-1,4,-3),\qquad(4,-3,-1).
\]

最初の二列の determinant は 3−16=−13、kernel は C(1,1,1)。従って各 λₗ の三つの multiplier は共通になり、その common combination を差し引いた g は全 Nᵢ⁰ を annihilate する。非 anchor 列では三 cross products が xⱼ⊥ を張り、anchor 列では他の二つが eⱼ⊥ を張るので N₁⁰+N₂⁰+N₃⁰=L₀。よって N₁+N₂+N₃=L が従う。

この witness は指定された一 triple の非空 open を示す。relabeling と irreducibility により全 triples で同時成立する open を得られる。witness で全ての他の normals を別途固定してはいない。b=2s+3 では 3h=dim L なので和は直和となる。

## 3. Packet decomposition と残余 ρ

s 個の disjoint triples に z=(cₗ,dₗ,cₗ+dₗ)、残る b−2s 個に独立 singleton coordinates を与える Z は rank b である。R の basis は三 label support の s 本の relations なので、§1 の kernel は §3 の packet kernels と singleton normals の literal direct sum に分解する。

各 packet map は three-normal span により onto であり、kernel dimension は

\[
\rho=3(b-s-1)-(2b-s)=b-2s-3.
\]

全 own conormal dimension は

\[
s\rho+(b-2s)(b-s-1)
=b^2-b-(2b+1)s
=3b^2-(b+s)(2b+1).
\]

これは universal dimension-count lower bound と一致するので、specialization が generic maximum tangent rank を実現する。

境界 b=2s+3 では ρ=0。各 packet の Gᵢ,Gⱼ,Gₖ が全て零となり、二つの独立 z vectors 上で F が零なので、その二次元 C summand 全体で F が零となる。したがって最後の C₀≅C³ へ支持を制限できる。単に次元が等しいという理由で支持を仮定していない。b>2s+3 では ρ>0 が残ることも原稿に明示されている。

## 4. Mixed-arm Lemma 2 の全 constraints

base B₀≅C³ では三 coordinate full marks の conormal に、B,C₀ の六 off-diagonal cells の scalar だけが残る。各 A* coordinate に対応する二 scalar に、y=(1,1,1)、z=(1,1,1) と z=(1,2,3) の二つの first-only probes を当てると、係数が異なる 2×2 system が得られ、それぞれ非零 determinant を持つ。

各二次元 growth block では、同じ三 full marks の second arms が M₀,M₁ の両方の diagonal を零にする。この制約は元の三点の actual tangent directions であり、別途自由な対角条件を付け加えていない。

三 cube roots μ について x_μ=(1,μ²,μ) は独立で、原稿の cyclic matrix T に対し x_μᵀT=μx_μᵀ が成り立つ。actual third-only arms から

\[
x_\mu^T(\mu M_0+M_1)=0
\quad\Longrightarrow\quad M_1=-TM_0
\]

となる。追加 first-only probe は M₀(1,1,1)ᵀ=0。zero-diagonal と row-sum の条件で M₀ を三変数 a,b,c にした後、−TM₀ の diagonal は (−b,c,a) だから全て零となる。従って growth block 全体が消える。

blocks の数から additional third-only arms は 3s、first-only arms は s+2。全て actual factor pairs であり、異なる二腕系の factors を無条件に同一視する操作を用いていない。

## 5. 二つの opens の共通性

主定理では第三因子の packet pattern と singleton basis を固定し、全 t 個の actual pair variables (xᵢ,yᵢ) は unrestricted に残る。packet elimination の条件はこの pair space の非空 open である。

C₀-supported conormal に対して、singleton 三 labels は actual full tangent conditions を、他の 3s labels は exactly actual third-only conditions を課す。後者の first/second arms は zᵢ が C₀ の外にあるため既に零となる。したがって residual problem は Lemma 2 の system と文字通り一致する。

Lemma 2 の full-rank open は同じ pair space と external probe variables の product 上で非空であり、packet-open の pullback も非空である。有限交差は非空となる。二つの特殊 witness を同じ tuple として扱う必要はなく、原稿もそれを要求していない。固定された z pattern は両 opens の間で変わらない。

## 6. 全 E に対する exactness

共通点で own conormal の dimension は 3(s+2)。s+2 probes の evaluation map は、この空間から ⊕₁^{s+2}A* への square map で、full conormal が零になるため isomorphism である。従って全 3(s+2) scalar rows が独立であり、E≤s+2 の任意 prefix は正確に 3E 次元を除く。E>s+2 は probes を追加すればよい。

この実際の tuple における upper bound と、各 full tangent の最大 dimension 2m+1 及び各 first-only arm の最大 dimension 3 に由来する universal lower bound を合わせて、generic f₃ の exact formula を得る。単に E=s+2 で零となることから、根拠なく全 E の独立性を推定しているわけではない。

## 7. 原 square への条件付き interface

outside arms E=r−3(m−1)/2 を代入すると local saturation 条件は r≥2m−1 である。§6 の global split は retained distinct-slope pair theorem に加えて

\[
2\le\nu=\lceil(m^2-r)/(m-1)\rceil\le m,
\qquad G\,3(m-1)/2+D\nu\le r
\]

を課す。これらを全 odd formats で証明したとは記されていない。

leftover labels の first factor を零にする場合は、rank-one parameterization の polynomial Jacobian における witness と理解する。残る first arms はその点でも実際の derivative columns であり、full minor の非零性は nearby nonzero first factors へ保存される。従って最終的には r 個の nonzero rank-one points の full tangents を得られる。これは singular tensor zero を smooth Segre point と誤認する議論ではない。

各 local block の outside first arms は他 blocks の first factors に依存しないため、local rank-opens は共通 global factor space へ非空に引き戻される。配分と pair assumptions が成立する場合の結論としては正当である。

## 8. 範囲

主 theorem は self-contained な actual dependent-column construction と residual interpolation の合成である。通常の unmarked secant 非欠損性から first-only interpolation を自動推論してはいない。worldwide priority、全 historical results の再証明、元 Friedland 予想全体の解決、幾何の Lean 検証を主張していない。今回も新たな数値 rank tests は実行していない。
