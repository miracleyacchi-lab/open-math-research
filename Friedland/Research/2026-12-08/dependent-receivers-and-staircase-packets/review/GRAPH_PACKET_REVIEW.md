# Graph-tag / collision-packet 証明の独立監査

監査日: 2026-12-08 JST。担当: literature agent。原稿・repository は変更していない。

## 結論と固定対象

以下の retained actual anchor / sector / pooling / repeated-slope donor 補題を前提に、任意単純グラフ receiver 定理と高次 collision-packet transfer の論証に欠落を認めなかった。これは条件付き構成定理の数学レビューであり、元の Friedland 予想の全面解決、全履歴の再証明、全 geometry の Lean 検証を意味しない。

- 基準: `3538217455574830ca602cf0045ac932307da141`。
- 読み取り対象 HEAD: `f5f51f7b0f5e9c672af52e7f910f8bdf88091737`。
- 主原稿: `research/Friedland/Research/2026-12-08/graph-tag-collision-packets/PROOF.md`。
- 主原稿 SHA-256: `184821717d7bb6052e2b3d2b2ffab897d720ca5d1a8e530df615f0998fbcebe8`。
- 主原稿 git blob: `43ecbf36feb4306459a3888dbb918d49d93be7fd`。

比較対象は新しい 3 commits。`26d57eb` が graph / packet、`f5f51f7` が H1 検証・提出状況、`31bb229` は別問題のため数学レビュー対象外。差分 24 paths のうち Friedland 関連 20 paths と retained dependencies 5 paths の identity を保存した。25 files は全て HEAD の bytes と一致し、retained 5 files は基準から不変だった。詳細は `SOURCE_IDENTITIES.json`。この一致検査と以下の選択的数学レビューを混同しない。

## 1. Receiver 定理の正確な量化

複素数体上で、第一因子の次元 3、二つの長因子の次元を共に m とする。条件は

\[
3\mid m,\qquad v\ge1,\qquad m\ge6v,\qquad e\ge0,
\]

\[
t=m+v,\qquad E_0=\frac{m(m+2-2v)}3-(m+v),\qquad
w=\max\{0,v-\lfloor3e/2\rfloor\}.
\]

own full tangents が t 本、external first arms が E₀+e 本ある。任意の w 辺の**単純グラフ**を external labels 上に固定し、各辺 ij に任意の固定非零ベクトル uᵢⱼ∈A を与えたとき、その二つの scalar cross evaluations を追加して conormal を零にする actual factors の非空 Zariski open が存在する。uᵢⱼ 間の独立性・相異性は不要である。各辺の方向は固定してから actual factors を選ぶという量化も保たれている。

同じ actual model の generic pre-tag corank は retained optimal-pooling 定理により [2v−3e]₊。したがって一辺が与え得る高々二つの独立 scalar conditions から、必要辺数は少なくとも ceil([2v−3e]₊/2)=w となり、今回の上界は一致する。特殊な s=0 witness 自体が pre-tag の generic rank を達成する必要はない。generic pre-tag 条件の非空 open と full augmented rank の非空 open を交差すれば両方を同時に満たせる。

## 2. Home-edge scaling と交差区画の商

一辺に一つの 6-dimensional anchor を割り当て、各 incident vertex i に一つの home edge h(i) を選ぶ。辺 ij の endpoints のうち home がその辺である数を dᵢⱼ∈{0,1,2} とする。そこへ 5−dᵢⱼ 本の pure anchor probes、他のアンカーへ 5 本を置く。Σdᵢⱼ=|V| なので、pure probes の総数は E₀−|V|。各 vertex に一つの actual external label を対応させると合計は E₀ に戻る。|V|≤2w≤2v≤E₀ により probe budget 内で実行できる。既存の external label の名称は relabel 可能で、追加 e 本を特定の固定ラベルに拘束していない。

vertex の各 incident anchor 上の y,z components は独立変数であり、nonhome anchor 上では両方を s 倍する。s=0 で radial first arm は home の probe になる。一方、先に埋めた ordered cross sectors の商において、隣接 i,j の共有 diagonal support は辺 ij の anchor **一つだけ**である。ここで単純グラフの仮定を用いる。したがって ordered と reversed の tag は共に s^(2−dᵢⱼ) を因子に持つ。

この正規化は商へ射影した後に行う。非零 s では元の tag のスカラー倍と、既に張られている cross-sector columns の差として正当化できる。s=0 の多項式極限を評価し、その diagonal minor が非零なら、ある非零 s でも元の augmented system は full rank となる。unprojected matrix 全体を割って極を無視する操作ではない。cross sectors を埋める条件は s に依存しない pure factors 上で確保している。

## 3. 固定された edge vectors と同時非空性

retained (3,6,6) template は seven own points、five first probes、二つの ordered tags によって full rank を達成する。d=0 なら nonhome endpoint pairs を相異なる二つの pure probe pairs へ、d=1 なら nonhome endpoint を home とは別の pure probe pair へ特殊化できる。d=2 では双方が既に home probes である。元の非零 tag direction を所与の uᵢⱼ へ送る GL(A) 作用により、固定された任意の非零 direction について同じ rank-open が非空となる。

異なる anchors の GL(A) を一つの固定 cross-sector witness へ同時適用する必要はない。各条件が、同じ irreducible product of free component variables 上で非空 open であることを示せば十分である。共有 vertex label でも、異なる anchors に属する local components は別変数である。局所 witness を作るための component の一致は非空性の証明のための特殊化であり、全体の parameter space に追加する恒等制約ではない。

untagged anchors は v−w 個で、それぞれ残余次元 2。retained pooling による必要 extra arms は ceil(2(v−w)/3)≤e なので、tagged と untagged の full rank opens 及び cross-sector opens は同一空間で同時に成立する。この議論は有限の任意単純グラフに対する記号的論証で、triangle / star / K₄ の有限実験からの外挿ではない。

## 4. 高次 τ-packet と actual tangent span

各 donor cluster の labels を 1,…,k とし、packet j は全辺 (j,l), l>j を含む。packet j 全体を一つの receiver に割り当て、その receiver 内の固定非零方向を uⱼ とする。未使用 packet は uⱼ=0、uₖ=0 とする。実際の第一因子を

\[
x_j(\tau)=x_{\mathrm{cluster}}+\tau^j u_j
\]

と置くと、j<l について実際の二つの long-arm columns の差は

\[
x_j(\tau)\otimes y_j\otimes z_l
-x_l(\tau)\otimes y_j\otimes z_l
=\tau^j(u_j-\tau^{l-j}u_l)\otimes y_j\otimes z_l.
\]

逆順も同様である。τʲ で割った差は多項式で、τ=0 の値は uⱼ⊗yⱼ⊗zₗ と uⱼ⊗yₗ⊗zⱼ。前の powers は差から厳密に消えており、formal relation の独立性を別途仮定していない。packet の全辺で同じ uⱼ が使われることは receiver 定理の量化で許されている。

各 unordered pair は一つの packet のみに属す。receiver ごとに必要な w_g 辺だけを選んでも単純グラフとなる。τ=0 では donor first factors には stipulated cluster slope equalities が残るが、receiver の external arms / tags は donor の first slopes に依存しない。従って receiver の rank-opens は common actual long-factor space へ非空に引き戻される。donor 自身の rank-open も、自由な cluster slopes と long factors の同じ全体空間に非空に引き戻される。その有限交差を取れる。

この共通 tuple 上で pure columns と normalized differences の τ=0 minor が full となる。非零 τ へ移せば normalized differences は全て元の tangent span に属するため、元の r actual full tangents が ambient tensor space を張る。

## 5. Donor と配分の条件は残る

定理は a=3G+2D、r=ceil(am²/(a+2m−2))、H=m²−r、h=m−1 を用い、各 receiver に上記 range と e_g=r−m(m+2−2v_g)/3≥0 を課す。各 donor の t_i≤m と cluster sizes k に対して

\[
\sum k=t_i,\quad C_i=\sum\binom{k}{2},\quad
2\max k\le t_i,\quad 2\max\binom{k}{2}\le C_i,\quad
C_i\le h t_i-H
\]

が必要である。最後の不等式は retained donor lemma の external arm budget と一致する。全 own counts の和も r でなければならない。

各 packet は receiver 一つへ丸ごと割り当てるか unused とする。各 receiver に w_g 以上の辺を配れることは**依然として仮定**であり、ΣC_i≥Σw_g だけへ緩和していない。高次 construction が改善したのは cluster k の全 binom(k,2) edges を供給に数えられる点であり、任意 packet multiset の任意需要への分割を自動で保証したわけではない。

perfect budget の double/triple gate も整合する。p doubles、q triples、s singletons では t=2p+3q+s、C=p+3q、packet は q 個の 2 と p+q 個の 1。合計が需要に一致すると、配分の必要十分条件は Q≤Σ floor(w_g/2)。t と b=C を固定した最小 triple 数 q=max(0,ceil((2b−t)/3)) は singleton 非負条件から出る。p=b−3q の非負及び retained balance 条件を追加すると原稿の reject 条件になる。q を増やしても負の p 又は固定 balance failure を救えない。

## 6. 検証記録の範囲

保存された `VERIFICATION.txt` は graph / prime controls 10 件と triangle original matrix rank 972 の成功を記録している。odd extra-arm の置き方による初回失敗及び二つの seed の modulo 1013 cross-sector failure も保存され、最終修正版との区別がある。commit 内の短い `triangle_check.py` はその commit 時点で別途実行していないと明記されている。今回の監査でもこれらの数値実行は再度行っていない。

`GraphPacketBudget.lean` は packet conservation、slack identity、二例の整数恒等式を述べる 4 定理である。graph geometry、generic rank-opens、τ-degeneration 全体の formal proof ではない。以前の CI success の固定 HEAD は 39dc908 であり、今回の新原稿や新 Lean candidate の認証へ転用できない。

二例の critical ranks は上の構成定理の範囲で得られる。これらが全公開文献又は全 archive に対して初出であるという優先性の主張は確認していない。未解決として残るのは全 format での構成・packet allocation、3 の倍数でない widths、receiver anchor range を外れる領域、dense exchange、幾何の完全形式化である。

## 7. Retained dependencies

全て repository `research/` からの相対 paths。identity は同伴 JSON を参照。

| Source | 今回使用した内容 |
|---|---|
| `Friedland/Research/2026-12-08/optimal-pooling-and-normal-charts/tagged/PROOF.md` | optimal pre-tag corank、実際の extra-arm pooling、同一因子上の open |
| 同上 `sources/TAGGED_TRIPLE_RECEIVER.md` | finite (3,6,6) tagged anchor、ordinary / cross-sector の actual witnesses |
| `Friedland/Research/2026-12-08/uniform-collision-receivers/matrix/REPEATED_PAIR_DONORS.md` | repeated-slope donor の balance と actual external-arm rank |
| `Friedland/Research/2026-12-08/forest-collision-transfer/PROOF.md` | 旧 forest transfer と path-loss の比較 |
| `Friedland/Research/2026-12-08/full-normal-band-and-forest-capacity/README.md` | 直前までの研究範囲・未解決箇所 |

2025 年の t-distributability 先行定理との関係は `PACKET_ALLOCATION_PRIMARY_SOURCE.md`、H1 候補群の更新は `H1_STATUS_REVIEW.md` に分離した。
