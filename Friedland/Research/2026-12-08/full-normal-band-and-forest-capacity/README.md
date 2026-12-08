# Friedland 研究継続：normal map の全中帯と forest donor の閉じた容量式

2026-12-08 JST。開始時の main は 39dc908de1d23f08c059553cccf172e05e1c4dc0。

今回の一般証明は、(1) 実際の normal map の gcd 条件を除去すること、
(2) 共通の第一因子を固定した Grassmann span map の像・一般 fiber を正確に求めること、
(3) forest donor の cluster 分割を最大供給量の閉じた式へ置き換えること、である。
元の square critical 親は未解決であり、以下の条件付きの接続を無条件の完成とはしない。

## 1. 引き継いだ目標と履歴

対象とする square format は \(\mathbb C^a\otimes\mathbb C^m\otimes\mathbb C^m\)。
臨界点数と空間次元は
\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,\qquad N=am^2.
\]
元の課題で必要なのは、同じ \(r\) 組の因子 \((x_i,y_i,z_i)\) に対し、
\[
\sum_{i=1}^r\left(
 \mathbb C^a\otimes y_i\otimes z_i+
 x_i\otimes\mathbb C^m\otimes z_i+
 x_i\otimes y_i\otimes\mathbb C^m
\right)=\mathbb C^a\otimes\mathbb C^m\otimes\mathbb C^m
\]
を示すことである。三つの腕で因子を共有する条件を保つ。
この全射性と \(r(a+2m-2)\ge N\) のパラメータ下界が、一般 rank の等式を与える。
一般 rank は Zariski 一般のテンソルの rank であり、全テンソルの rank が同じという意味ではない。

前回の indexed history audit は、334 台帳見出し、1187 distinct Markdown destinations、
1322 aliases に対応する 1105 unique bodies、41 chat catalog blobs の同一性を確認した。
今回はその記録を再利用し、342a8bb から 39dc908 までの更新を比較した。
全履歴の独立再証明や世界中の関連文献の網羅を主張しない。
[差分比較](history/LITERATURE_HISTORY_COMPARE.md) と
[前回の履歴・文献監査](../optimal-pooling-and-normal-charts/HISTORY_AND_LITERATURE.md)
を参照。今回直接用いる13依存先は [SOURCE_DEPENDENCIES.json](SOURCE_DEPENDENCIES.json)
に commit・blob・SHA-256・bytes を固定した。

直近の forest collision transfer、receiver の整数凸性による配分、
PR 169348 の還元 merge は今回の新規成果として数えない。

## 2. 実 normal map の全中帯を証明

### 正確な定義

\(p,k\ge1,\ w\ge2,\ d=p+q,\ \dim A=d,\ \dim B=k+w,\ t=dw-q\) とする。
一般に固定した実際の rank-one pairs \((x_i,y_i)_{i=1}^t\) から
\(P=\langle x_i\otimes y_i\rangle\) を作り、一般の \(y_*\in B\) も固定する。
\(R_Y=(P+A\otimes Y)^\perp\) と置き、\(\dim R_Y=q\) および評価 rank \(q\)
となる開集合上で
\[
\Psi:\operatorname{Gr}(k,B)\dashrightarrow\operatorname{Gr}(q,A^*),
\quad Y\longmapsto \operatorname{ev}_{y_*}(R_Y)
\]
を考える。\(I=\dim\overline{\operatorname{im}\Psi}\) とする。

今回の主定理は
\[
\boxed{w\le q\le w(w-1)\quad\Longrightarrow\quad I=\min(kw,pq)}
\]
であり、任意の正整数 \(p,k\) に成立する。
[完全証明](normal/PROOF.md) の固定 hash は
84bf156d72afd622eafe57040324d81e8e5ac1eb078d2ff80b09233ae9c3dbd8。

前回は \(q-\gcd(q,w)\le w(w-2)\) を仮定していた。
新しい証明は残る上側の帯を埋め、例えば \(w=3,q=5\) の全 \(p,k\)、
\(w=4,q=11\)、\(w=5,q=17,18,19\) を一様に扱う。
個別の有限体計算から全範囲へ外挿していない。

既存の shared-normal-chart は \(\min(p,q)\le w-1\) を既に扱う。
したがって既存結果との合併では \(1\le q\le w(w-1)\) の全範囲が確定する。
また \(q\ge w(w-1),\ k\le p(w-1)\) の source-full な範囲も旧 normal proof
§9–10 に既出であり、今回の新しい被覆としては数えない。

### 共有第一因子を固定する補題

\(\dim V=w,\ \dim E=u\ge1,\ 1\le q\le wu,\ c=wu-q\) とする。
\(\ell_1,\ldots,\ell_q\in V\) を固定し、どの高々 \(w\) 個も独立とする
（full spark）。この同じリストをすべての root で共有する。

\[
\Phi:(\mathbf P(E))^q\dashrightarrow\operatorname{Gr}(q,V\otimes E),
\quad([v_\alpha])\longmapsto
S=\langle\ell_\alpha\otimes v_\alpha\rangle
\]
を、表示した \(q\) 個が独立な開集合上で定義する。今回得た正確な式は
\[
\boxed{\dim\overline{\operatorname{im}\Phi}=q\min(u-1,c).}
\]
さらに一般の \(S\) では
\[
\dim\bigl(S\cap(\ell_\alpha\otimes E)\bigr)=\max(1,u-c)
\]
が全ラベルについて同時に成り立つ。

したがって \(\Phi\) が Grassmannian に支配的であるための必要十分条件は
\(c<u\)。\(c\ge u-1\) では、交差の唯一の直線から各 \([v_\alpha]\) を戻せるので
像への双有理写像となる。境界 \(c=u-1\) では Grassmannian 自体への双有理写像である。
\(c<u\) での一般 fiber は
\[
\prod_{\alpha=1}^q\mathbf P^{u-c-1}
\]
中の、積ベクトルの wedge が非零となる非空開集合である。
[像次元・fiber の完全証明](normal/SHARP_FIXED_NORMAL_IMAGE.md) と
[最終 hash に対する別担当のレビュー](reviews/SHARP_IMAGE_REVIEW.md) を参照。

証明の核心は、\(F_\alpha=\ell_\alpha\otimes E\) と置いたときの
\[
\operatorname{rank}(d\Phi)
=\sum_{\alpha=1}^q\bigl(u-\dim(S\cap F_\alpha)\bigr)
\]
である。各ラベルの微分は \(S\) の異なる基底ベクトルの像を独立に動かす。
座標 slot へのラベル配置で各交差の最小値を実現し、同じ既約なパラメータ空間上の
有限個の非空開条件を交差させて、すべてのラベルで同時に実現する。

### 抽象行を実際の積へ戻す箇所

旧 normal chart で、root \(j\) の lift \(a_{j1},\ldots,a_{jw}\) を
\(\sum_i a_{ji}=0\) とし、その span を \(U_j\) とすると、
\(\dim U_j\le w-1\) で、実際の微分行
\[
D_{\alpha j}=\ell_\alpha\otimes v_{\alpha j},\qquad v_{\alpha j}\in U_j
\]
を任意に同時指定できる。原像 \(n_0\) を
\[
n=n_0-\frac{\ell_\alpha(n_0)}{\ell_\alpha(\mathbf1)}\mathbf1
\]
へ補正することで、実際の rank-one basis を保ったまま必要な零和条件を満たす。

\(u=w-1\) とし、補助空間 \(E=\bigoplus_{j=1}^p E_j\) から一つの共通写像
\(L:E\to Y_0\) を選ぶ。主証明 Lemma 2 は、各 \(V\otimes E_j\) の \(q\)-plane
をこの共通写像で送った全体が \(\min(pq,wk)\) 次元になる非空開条件を、
独立な方程式の具体的配置で証明する。
先の固定 \(\ell\) の支配性を使ってこの開条件を実際の行へ引き戻す。
\(L(E_j)\) が重なっても、また \(k<u\) でも論理は変わらない。

Friedland の Theorem 6.3 は一定の次元範囲の一般 matrix subspace が
rank-one matrices で張られると述べるが、一方の因子を事前に固定し
全 root で共有する量化はその結論に含まれない。
今回の追加議論はその量化を直接処理する。
[一次文献との比較](history/ROW_RANK_PRIMARY_SOURCES.md) を参照。
世界的な優先権の主張はしていない。

## 3. Forest donor の整数分割を消去

\(t\ge2\) 個の own labels を正の cluster sizes \(k_1,\ldots,k_s\) に分ける。
\[
C=\sum_j\binom{k_j}{2},\qquad
P=\sum_j(k_j-1)=t-s,\qquad
M=\sum_j\lfloor k_j/2\rfloor.
\]
\(C\) は衝突 cost、\(P\) は全 receiver に分配できる forest edge 数、
\(M\) は一つの receiver に渡せる edge 数である。
保持する実 donor 定理の仮定は
\[
2\max_j k_j\le t,\qquad
2\max_j\binom{k_j}{2}\le C.
\]

非負整数の予算 \(b\) に対し、\(C\le b\) のもとでの最大 \(P\) を
\(P_*(t,b)\) とする。次で厳密に計算できる。
\[
b_0=\min\!\left(b,\binom t2\right),\quad
z=1+\left\lfloor\frac{2b_0}{t}\right\rfloor,\quad
s_0=\left\lceil\frac{zt-b_0}{\binom{z+1}{2}}\right\rceil.
\]
まず \(s=\max(s_0,\,2+(t\bmod2))\) とし、次の二つだけ補正する。

- \(s=t-1\) なら \(s=t\) とする。
- \(t=7,s=3,b<6\) なら \(s=4\) とする。

このとき
\[
\boxed{P_*(t,b)=t-s.}
\]
通常の最大化 partition は大きさの差が高々1の均等分割でよい。
唯一の追加形 \(t=7,s=3\) では \((3,3,1)\) を使う。
\(t=1\) は最初の balance 条件を満たせず、この公式の対象外である。
[全サイズの証明](forest/FOREST_CLUSTER_CAPACITY.md) の固定 hash は
9c0ec8eb9bb2cde95c0c24098e76d8632302b0d0d548d30bdd004cc9e65982f6。

証明では、サイズ差を縮める交換により均等分割の最適性を示す。
さらに全正整数 \(k\) に対する
\[
\binom k2-zk+\binom{z+1}2=\frac{(k-z)(k-z-1)}2\ge0
\]
が、予算内で可能な cluster 数の正確な下界 \(s_0\) を与える。
均等分割が二つの balance 条件に違反する全例を分類すると、
上記の補正だけが残る。

### 元の actual forest transfer への正確な帰結

既存の receiver 仮定、点数の和、および \(a=3G+2D\) の分解を保持する。
\(H=m^2-r,\ h=m-1\) とし、donor own count を \(2\le t_i\le m\) に固定する。
その予算は \(b_i=ht_i-H\ge0\)。receiver の需要を \(w_g\) と書いて
\[
S=\sum_iP_*(t_i,b_i),\qquad
W=\sum_g w_g,\qquad w_{\max}=\max_g w_g
\]
と置く。最大化 partition が持つ単一 receiver 容量の和を \(M_*\) とする。

常に \(W\le S\) が必要で、\(W\le S\) と \(w_{\max}\le M_*\) がそろえば十分である。
各 cluster の \(\lfloor k/2\rfloor\ge(k-1)/2\) から \(M_*\ge S/2\) なので、
\[
w_{\max}\le W/2
\]
という需要条件の下では、
\[
\boxed{\text{適切な cluster 分割が存在する}\ \Longleftrightarrow\ W\le S.}
\]
この場合、cluster-pattern の変数はすべて消える。
同じ需要を持つ receiver が二つ以上ある場合も含む。
donor own counts 自体や receiver の選択が全 \((a,m)\) で可能だとする結論ではない。

集中需要では総供給最大化と単一 receiver 容量最大化を区別する。
例えば \(t=7,b=6\) の総供給最大化 \((3,3,1)\) は \(P=4,M=2\) だが、
\((2,2,2,1)\) は \(P=M=3\) である。一つの receiver の需要3を満たすには
後者を使える。このため、選んだ最大化 partition の \(M\) が足りないだけで
不可能とは判定しない。
[集中需要の厳密な適用限界](forest/CONCENTRATED_DEMAND_SCOPE.md) を参照。

## 4. 原問題へ残る接続

normal map の一つの像次元が最大であることから、
全 block を同じ元の因子で同時に充足できることは自動ではない。
また forest の正確な容量式から、臨界点数で receiver と donor の点数を
全 format に配分できることも自動ではない。

今回の証明で残る義務は、元の点数予算と receiver の適格条件を同時に満たす
一様な配分、独立でない marked columns を含む normal-map の合成、
実際の共有因子に対する scalar determinant の非消滅である。
既存の全 label-subset cut が通るという結果だけでは、この最後の独立性は出ない。
[元の tangent への接続条件](normal/BRIDGE_TO_ORIGINAL.md) に条件と未証明箇所を記す。

## 5. 検証、形式化、提出状態

主 normal proof、sharp image supplement、forest capacity theorem は、
それぞれ最終原稿の hash を指定して別担当が数式と量化を点検した。
root も微分式、同時開条件、共通 quotient、整数の端点と適用条件を確認した。
これは研究内のレビューであり、外部査読または幾何の Lean 証明ではない。

forest の原不等式を直接使う検証を root で再実行した。
\(1\le t\le30\) の全 28,628 partitions、465 prescribed-supply minima、
4,585 budget maxima、4,582 closed-inverse comparisons が一致した。
全サイズの証明は交換操作と整数恒等式であり、この有限列挙は転記検証である。

actual normal の検証は、同じ整数係数 recipe を二つの有限体と有理数上で使い、
正規化した実 rank-one annihilator から解いた raw derivative を、
独立に組み立てた \(\ell_\alpha\otimes v_{\alpha j}\) と全 entry 比較する。
[実行記録](controls/actual_normal/README.md) と [root replay](controls/ROOT_REPLAY.json) に保存した。
計41系・118,307成分が一致し、3件の有理数 rank は15・20・44。
初回の一つの特殊化では零係数により両素数で rank 3/4 となった記録を残し、
別の明示的座標構成で rank 4/4 を確認した。全18形状で同一有理構成の両素数
最大 rank witness がそろい、root の再実行も一致した。一般定理はこれらの有限例に依存しない。

PR 169348 は 2026-12-08 16:11:06 JST に merge されたことを GitHub REST で確認した。
受理されたのは root reduction で、原予想や未完の子命題の証明ではない。
[readback](history/PR169348_READBACK.json) を保存した。
今回、新しい幾何 Lean module や公式 submission は作成していない。

## 6. ファイル案内

| ファイル | 内容 |
|---|---|
| [normal/PROOF.md](normal/PROOF.md) | 全中帯の実 normal map 定理 |
| [normal/SHARP_FIXED_NORMAL_IMAGE.md](normal/SHARP_FIXED_NORMAL_IMAGE.md) | 固定第一因子の像次元・双有理性・一般 fiber |
| [normal/BRIDGE_TO_ORIGINAL.md](normal/BRIDGE_TO_ORIGINAL.md) | 元の full tangent へ戻す十分条件と未証明の接続 |
| [forest/FOREST_CLUSTER_CAPACITY.md](forest/FOREST_CLUSTER_CAPACITY.md) | 全サイズの最小 cost・最大 supply |
| [forest/CONCENTRATED_DEMAND_SCOPE.md](forest/CONCENTRATED_DEMAND_SCOPE.md) | 集中需要で必要な追加条件 |
| [forest/CAPACITY_CHECKS.json](forest/CAPACITY_CHECKS.json) | root replay 済みの有限整数検証 |
| [history/ROW_RANK_PRIMARY_SOURCES.md](history/ROW_RANK_PRIMARY_SOURCES.md) | 一次文献を今回の構造へ適用できる範囲 |
| [history/LITERATURE_HISTORY_COMPARE.md](history/LITERATURE_HISTORY_COMPARE.md) | 最新台帳・提出・Lean の状態差分 |
| [reviews/ROOT_REVIEW.md](reviews/ROOT_REVIEW.md) | root の最終数学レビューと検証範囲 |
| [SOURCE_DEPENDENCIES.json](SOURCE_DEPENDENCIES.json) | 使用する保存済み原本の同一性 |
| [MANIFEST.json](MANIFEST.json) | この package の固定ファイル同一性 |
