# Multiple-of-three receiver: 最終 hash 独立レビュー

2026-12-08 JST。担当: literature agent。作成者 uniform_proof の凍結宣言後、対象 file の bytes と hash を再確認した。原稿・repository の編集、新しい数値テストは行っていない。

## 対象と結論

- 対象: `/workspace/scratch/811277683bbe/dependent_marked_continuation/GENERAL_MULTIPLE_THREE.md`
- SHA-256: `86a473b834d865789252cf0966f9dcc45038aeac59b5df6cd878d94d748fdfdd`
- bytes: 12327。
- 結論: **主定理及び明示された divisible-count application に数学的な欠落を認めない。**

対象の式は、n≥1、b,c≥2n、E≥0 に対して

\[
f_3(b,c,3n,E)=[3bc-3n(b+c+1)-3E]_+.
\]

ここで full tangents と first-only arms は全て actual factors から作られる。既存 AOP induction からの帰結との重複を明示しており、新しい rank theorem の世界的初出を主張していない。

## 1. Packet の仮定と B 分割

b≥2n+1 の部分で H=b−2n−1≥0、h=2b−3n−1 とする。B の分割 3+2(n−1)+H=b は正確である。三 own marks を B₀ の座標へ置き、他の 3n−3 actual pairs を各二次元 B-block に三つずつ配る。最後の H lines に marked second factors を置かないことは非空性を示す特殊化として合法である。

二次元 C-packet の own third vectors は (1,0),(0,1),(1,1)、三次元 packet は ordered basis に固定する。両 lemma と後の global construction で、この固定 pattern が一致している。marked pair variables (xᵢ,yᵢ) は unrestricted に残る。

## 2. 二次元 packet の actual equations

三 own second arms により、各 B coordinate 上の行列は

\[
M=\begin{pmatrix}0&a\\b&0\\c&-c\end{pmatrix}
\]

となる。B₀ の各座標では、その点の first arm と third arm が a,b,c を全て零にする。第三 own mark の third vector が二点の和であることも、この計算に含まれている。

growth B² の first vectors (1,2,3) と (2,3,1) による actual third-only equations は、それぞれ一 scalar の行列

\[
M(x,d)=\begin{pmatrix}0&d/x_1\\-d/x_2&0\\d/x_3&-d/x_3\end{pmatrix}
\]

を残す。第三 pair ((1,1,1),f+g) の二 equations は

\[
\begin{pmatrix}-1/6&2/3\\2/3&-1/2\end{pmatrix}
\]

となり、determinant は 1/12−4/9=−13/36。従って両 scalars が零になる。この係数は actual rows から直接得られ、任意の独立 normal vectors を仮定していない。

残る H lines には各三変数があり、first-only probe (uⱼ,(1,2)) の値 (2a,b,−c) によって全て消える。よって必要 probe 数 H が実現する。probe 前の dimension-count lower bound は

\[
6b-3(b+3)-2(3n-3)=3(b-2n-1)=3H.
\]

full witness と各 probe の高々三 conditions を合わせると、この lower bound が実際に達成される。

## 3. 三次元 packet

B₀ は既レビュー済みの three coordinate full marks と二 first-only probes で飽和する。各 B² growth block の cyclic construction は、同じ三 own second arms の zero diagonals、三 actual third-only pairs、一本の first-only probe から成り、主証明の独立レビューで確認済みである。

各 leftover B-line には zero-diagonal 3×3 matrix が残る。C vectors (1,1,1) と (1,2,3) による二 probes は、各 row の二 off-diagonal unknowns に異なる係数を与えるので全てを消す。総数は

\[
2+(n-1)+2H=2b-3n-1=h.
\]

lower bound 9b−3(b+4)−3(3n−3)=3h と一致する。ここでも full marks の second arms を別の独立 arm families に置き換えていない。

## 4. Dependent C-blocks と同じ pair space

2n≤c≤3n では a₂=3n−c、a₃=c−2n とし、a₂+a₃=n、2a₂+3a₃=c。各 block に三 labels を配るため t=3n が全て使われる。二次元 blocks の三列は依存し、global Z の kernel dimension は 3n−c である。

global conormal の各 C-block への restriction は、そこに assigned された三 own labels の full tangent equations と、他の 3n−3 labels の actual third-only equations を満たす。first/second equations は assigned block にのみ作用し、third equations は各 block ごとに作用するため、局所 saturation から global saturation が従う。

各 packet の非零 minor は、全ての同じ 3n actual pairs とその packet の probe variables 上の多項式である。label permutation を含む各 local projection は surjective なので、local witness が global pair space に非空 open を与える。有限個のこれらの opens は一つの irreducible product 上で交差する。局所 witness 同士の因子を手動で同一視する必要はない。

probe budget は

\[
(3n-c)(b-2n-1)+(c-2n)(2b-3n-1)
=bc-n(b+c+1)=E_0.
\]

この範囲では E₀≥0。own conormal の lower bound が 3E₀ で、E₀ probes により零となるので、その共通点で own conormal の dimension は正確に 3E₀。probe map は同次元 target への isomorphism となる。従って全 scalar rows は独立で、任意 prefix の E probes が正確に 3E 次元を除く。padding と generic rank-openness により全 E の式が従う。

## 5. Free columns と境界

c≥3n の free C-coordinate 上では L=P⊥ の dimension は 3(b−n)。固定した Y⊂B、dim Y=b−n の quotient B/Y は n-dimensional であり、3n actual products が A⊗(B/Y) の basis を成す coordinate witness がある。この非零 determinant は generic pair rank も含意し、marked packet opens と同時に成立する。

Y の basis による b−n actual first-only probes は (P+A⊗Y)⊥ を零にする。したがって total count は nh+(c−3n)(b−n)=E₀ となり、同じ exact-dimension / prefix argument が適用できる。

b=2n、c≥2n+1 では long factors の交換が full tangents と first-only arms の両方を保つ。b=c=2n は (2n+1,2n) の H=0、E₀=0 witness を第一長因子へ射影すれば full span となる。一般の quotient を選べば各 finite marked factor を非零に保てるし、零が生じても polynomial minor の非零性を保つ perturbation で処理できる。ここで untruncated expected conormal が −3n であることと、actual corank が零であることは整合する。

## 6. Divisible-count global application

3≤a≤m、r=ceil(am²/(a+2m−2))=an、n≥1 を明示している。a>2 により

\[
r<am/2+1,
\qquad a(2n-m)<2,
\]

となり、integer 2n−m が正なら左辺は少なくとも a≥3 となるため不可能。よって 2n≤m で、pair count 2n と triple count 3n の必要範囲が満たされる。

a は二と三の和に分けられる。各 pair に 2n、各 triple に 3n own labels を置くと総 own count は an=r。outside first-only arms を加えた local signed corank は、どちらも d[m²−n(a+2m−2)] であり、critical ceiling の定義から非正となる。local full-rank opens は同じ global actual factor space に非空に引き戻されるので、元の r full tangents の spanning witness となる。

r が a で割り切れない場合にこの argument を延ばしていない。integer allocation の残りを dimension count だけで解決したことにもしていない。

## 7. 出典・検証の区別

主・矩形原稿の既レビュー hash と一致し、independent cross controls の source hash `d65f63de58e9526240e46ff3211b70b28fb1ae91422149e24fc70e0ffc6f6007` も確認した。cross controls の手消去を別途読み、必要な full-rank base facts と整合することを確認したが、新しい matrix execution はしていない。

AOP の exact induction は四つの既知 perfect leaves と、一長因子が dimension one の elementary boundary cases を用いて、この型の assembly を表現する。source comparison と今回の constructive proof を区別する原稿の attribution は適切である。full Friedland theorem、全 integer allocations、独立した geometry の Lean certification は主張されていない。
