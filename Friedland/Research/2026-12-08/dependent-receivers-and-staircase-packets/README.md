# 従属列を許す三次元 receiver と階段型 packet の正確な配分

2026-12-08 JST。元の Friedland 予想および担当する square parent は未解決。
本記録は、前回の `full-normal-band-and-forest-capacity` 以降の更新を取り込み、
従属する marked columns を含む実際の接空間の構成と、collision packet の配分を進めたもの。

**主な到達点は、点数が `3n`、二つの長因子の次元がともに `2n` 以上なら、
追加する first-only arms の本数を含む正確な次元公式が成り立つことを、
実際の因子で証明したことである。** 両方の marked lists が従属する場合を含む。
また、階段型 packet に対して、任意の需要を保証できる最大 receiver 数を閉式化した。

先行結果との関係も修正・明確化した。三次元 receiver の次元結論は
Abo–Ottaviani–Peterson の既知の帰納法と小さい perfect cases からの帰結であり、
次元公式の文献上の初出を主張しない。一般の universal partition 判定も
Arora–Dwivedi–Tripathi の既知定理である。ここでは、必要な exact predicate、
共有因子を保つ構成、従属列の核、階段型への適用、元の点数予算との接続を記録する。

## 1. 定義と一般の局所公式

複素数体上で `dim A=3`, `dim B=b`, `dim C=c` とする。
非零の実際の因子 `(x_i,y_i,z_i)` における affine tangent は

\[
T_i=A\otimes y_i\otimes z_i
 +x_i\otimes B\otimes z_i
 +x_i\otimes y_i\otimes C.
\]

`f_3(b,c,t,E)` は、`t` 個のこの full tangent と、`E` 個の実際の
first-only arms `A tensor u_e tensor v_e` の和の generic codimension とする。
`[x]_+=max(x,0)` と書く。

[一般定理と完全な証明](dependent/GENERAL_MULTIPLE_THREE.md)：

\[
\boxed{n\ge1,\quad b,c\ge2n
\quad\Longrightarrow\quad
f_3(b,c,3n,E)
=[3bc-3n(b+c+1)-3E]_+\quad(E\ge0).}
\tag{1}
\]

特に `2n<=b,c<3n` では、二つの長因子で marked lists がともに従属する。
独立な列を座標基底へ移す操作を、この領域に流用していない。
`b=c=2n` では own tangents だけで充満し、正部分を取る前の次元差は `-3n` である。

### 証明の構成

まず `b>=2n+1` とし、

\[
\eta=b-2n-1,\qquad h_3=2b-3n-1=n+1+2\eta
\]

と置く。三つの own labels を一つの第三因子 block にまとめる。
他の `3n-3` labels はその block 上で actual third-only arms を与える。

第二因子を、三次元 block 一つ、二次元 block `n-1` 個、一次元 block
`eta` 個に分けると、必要な actual first-only arms は次のとおり。

| 第三因子 block | 三次元の基底部分 | 二次元部分一つ | 一次元部分一つ | 全体の本数 |
|---|---:|---:|---:|---:|
| 次元2、own labels 3 | 0 | 0 | 1 | `eta` |
| 次元3、own labels 3 | 2 | 1 | 2 | `h_3` |

各項は実因子の明示的な小さい構成で証明している。次元2では第三因子の三列を
`(1,0),(0,1),(1,1)` とし、関係を実際に残す。次元3の二次元増分では、
巡回行列と三つの三乗根を用いた rank-one pairs が `M_1=-T M_0` を強制し、
一つの actual probe と零対角条件が残りを消す。

`2n<=c<=3n` なら、第三因子を次元2の block `3n-c` 個と次元3の block
`c-2n` 個へ分ける。全 labels はちょうど `3n` 個であり、probe の総数は

\[
(3n-c)\eta+(c-2n)h_3=bc-n(b+c+1).
\tag{2}
\]

block ごとの full-rank 条件は、**同じ自由な actual pair tuple**
`(x_i,y_i)` 上の非空開集合である。その有限交差を取るため、各 block の
特殊な witness を無条件に貼り合わせる必要はない。

`c>=3n` の自由列では `L=P^perp`, `P=span(x_i tensor y_i)` を用いる。
第二因子の次元 `b-n` の部分空間を消した商で、`3n` 個の actual pairs が
基底を張る非空条件から、一列につき `b-n` probes で正確に補間できる。
残る `b=2n` は因子交換と射影で処理する。

充満時の probe 数が universal dimension lower bound と等しいので、その
全 scalar rows は独立である。したがって任意の prefix も三次元ずつ次元を減らす。
これで式 (1) は充満時だけでなく、すべての `E` について成り立つ。

## 2. 従属関係を残す正確な核の表示

[構造証明](dependent/PROOF.md) は、一般の full-rank map
`Z:C^t -> C`, `Z e_i=z_i` に対して、

\[
P=\langle x_i\otimes y_i\rangle,\quad L=P^\perp,
\quad R=\ker Z,\quad
N_i=(P+A\otimes y_i+x_i\otimes B)^\perp
\]

を用い、own conormal を実際に

\[
\mathcal K_Z\cong
\ker\left(
\bigoplus_iN_i\longrightarrow\operatorname{Hom}(R,L)
\right),
\qquad
(G_i)\longmapsto\left(\lambda\mapsto\sum_i\lambda_iG_i\right)
\tag{3}
\]

と同定する。これは次元比較ではなく、`Z` を通じて線形写像が降りるための
必要十分条件である。追加条件も、`Z beta=z` を満たす lift により

\[
\sum_i\beta_i\operatorname{ev}_y(G_i)=0
\tag{4}
\]

と書き、`R` 上で零になるため lift に依存しない。

さらに `t=b+s`, `b>=2s+3` では、generic actual pairs の任意の三つの
`N_i` が `L` を張ることを明示的な二列構成で証明した。
第三列を `(c,d,c+d)` の組にすると、各組の核の次元は `b-2s-3`。
境界 `b=2s+3` ではその核が消え、残る三列に補間を集中できる。
この構造情報は式 (1) の次元公式と区別して記録している。

[矩形の補足](dependent/RECTANGULAR_EXTENSION.md) は、この境界構成を
`b=2s+3`, `t=3s+3` のまま任意の第三因子次元へ拡張したもの。
そのうち大きい次元の公式は式 (1) に包含される。

## 3. 元の臨界 square 問題に渡せる範囲

[点数予算と残る障害の証明](CRITICAL_BUDGET_SCOPE.md) では、
odd `a>=9`, `m>=a` に対して

\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\quad H=m^2-r,\quad h=m-1,
\quad p=(a-3)/2,
\]

\[
\nu=\left\lceil H/h\right\rceil,
\qquad q=\left\lceil H/(2h)\right\rceil
\]

と置く。第一因子を一つの三次元部分と `p` 個の二次元部分に分けると、

\[
\boxed{3q+p\nu\le r}
\tag{5}
\]

なら元の `r` 個の full tangents の全射性が従う。
式 (1) は triple に `3q` 個、既存の exact pair theorem は pair ごとに
`nu` 個を割り当てることを保証する。`2q<=m`, `2<=nu<=m` も証明している。
この十分条件には `m/a` の上限がない。

とくに **`a` が `r` を割り切る場合は式 (5) が自動的に成立する**。
一般の `a>=3`, `m>=a` に対する同じ divisible-count 帰結は式 (1) の原稿 §6 にある。
いずれも文献上の新しい generic rank の主張として扱っていない。

式 (5) を全パラメータで成立するとしてはならない。
例えば `a=9` のすべての even `m>=218` ではこの割当はちょうど三点超過し、
すべての odd `m>=219` では二点超過する。有限探索ではなく、商と剰余の式から
一様に証明している。これらは他の既存手法で扱われ得るので、未解決の tensor family
や予想の反例という意味ではない。

また、最初の odd corner `t=3(m-1)/2` だけをすべての triple に使う案は、
担当範囲の臨界予算では成立しないことを証明した。このため、凍結した
`dependent/PROOF.md` §6 の条件付き帰結を担当範囲全体の解決として用いない。
式 (1) による可変点数と、その後にも残る整数配分を区別する。

## 4. 階段型 collision packet の正確な universal capacity

開始時に取り込んだ graph-tag theorem は、cluster サイズ `k` から
重み `1,2,...,k-1` の packet を取り出す。一つの packet は一つの receiver
へ丸ごと配り、内部の辺は必要な分だけ利用できる。

[配分の証明](allocation/PROOF.md) では、非自明 cluster の高さを
`h_1,...,h_N>=1` とし、

\[
T_x=x(x+1)/2,\quad K=\max h_i,\quad
C=\sum_iT_{h_i},\quad R_x=\sum_iT_{\min(h_i,x)}
\]

と置く。`K>=2` のとき、合計 `C` の**すべての非負整数需要**を実現できる
最大 receiver 数は正確に

\[
\boxed{\Gamma=1+\left\lfloor
\min_{1\le x<K}\frac{R_x}{x}\right\rfloor.}
\tag{6}
\]

`K<=1` は単位 packet のみなので `Gamma=infinity`。
各 distinct height 間で `R_x/x=A(x+1)/2+B/x` となり、
`A z(z+1)>=2B` となる最初の整数を区間へ制限すれば最小点を得る。
最大 cluster サイズまでの走査や、割当のバックトラックは不要である。

同サイズ、サイズ差が高々一、より一般に `L<=h_i<=K`, `K-1<=T_L`
なら `Gamma=N+1`。高さに上限を置かない count-only 保証も鋭く、

\[
N\ge1+\binom{G-1}{2}
\tag{7}
\]

が、任意の高さ混合について `G` receivers のすべての需要を保証する正確な閾値。
たとえば三つの receivers なら、任意サイズの非自明 cluster が二つでよい。

指定需要の合計を `W<=C`、正の需要数を `G_+` とすると、
`G_+<=Gamma` で配分できる。余り `C-W` を一つの需要へ加え、降順 greedy
で実現する。perfect 時は完全一致し、余りがある場合の総 overfill は `C-W`。
ただし式 (6) は universal quantifier の必要十分条件であって、ある一つの需要 tuple
に対する必要条件ではない。

これは先行 graph-tag theorem の**packet 割当部分**を閉じる。
receiver の `3|m`, `m>=6v` などの範囲、donor の balance/cost 条件、
全 own point 数の予算は引き続き必要である。式 (1) の plain receiver に
同じ graph-tag injection が使えると無証明に仮定してはいない。

## 5. 先行研究・履歴との対応

| 出典 | 今回の使用と位置づけ |
|---|---|
| Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777 | 元の generic rank 予想、臨界次元、例外の設定 |
| Abo–Ottaviani–Peterson, *Induction for secant varieties of Segre varieties*, Trans. AMS 361 (2009), 767–792 | actual partial-secant predicate、帰納法、使用する perfect 小ケース。今回の次元公式をその応用と位置づける |
| Arora–Dwivedi–Tripathi, *Improved Two-Colour Rado Numbers for Linear Equations with Certain Coefficients*, EJC 32(4) (2025), P4.63 | Definition 4、Proposition 6 の universal partition 判定。階段型への閉式化と actual collision への適用を分ける |
| 既存 `compressed-surplus-and-intermediate-triples` | `t=3n`, `b>=2n`, `c>=3n` の先行範囲。今回の構成は `2n<=c<3n` の共有従属列を含む |
| 前回 `full-normal-band-and-forest-capacity` | prescribed normal image、forest capacity、独立 marked columns を前提とする bridge の未完箇所 |
| concurrent `graph-tag-collision-packets` | 任意単純グラフの actual injection と高次 collision packet。今回の新規結果とは数えない |

詳細な exact predicates と還元は [AOP 照合](review/AOP_PARTIAL_SECANT_COROLLARY.md)、
[配分の一次文献](review/PACKET_ALLOCATION_PRIMARY_SOURCE.md)、
[graph-packet 監査](review/GRAPH_PACKET_REVIEW.md) に保存した。
「全公開文献を漏れなく調べた」「すべての過去の証明を独立に再証明した」とは主張しない。
直前の監査を引き継ぎ、開始時の新しい Friedland 関連20 paths と retained dependencies
5 paths の identity を確認し、今回使用する論証と一次出典を直接点検した。
最終統合前の concurrent update `0d889fa` にある one-third hyperplane の
有限構成と検証記録も読み取り、既存の更新として保持した。これを今回の成果や
再実行した証明書として数えていない。差分の同定は `INTEGRATION_RECORD.json` にある。

## 6. 検証と残る仕事

主な原稿は別担当による凍結 hash の数学レビューを行い、root でも共有因子、
従属関係、次元計算、端点、元の Jacobian への写像を再確認している。
最終の実行・hash 記録は `VERIFICATION.json` と `MANIFEST.json` にある。

[小さい cross 構成](controls/cross/PROOF.md) は、literal integer matrices の
行列式を直接計算した。

| `(dim A,dim B,dim C)` | actual cross system の全行列式 | A-probe ごとの rank |
|---|---:|---|
| `(3,3,3)` | `-1` | `18,21,24,27` |
| `(3,3,2)` | `-4` | `15,18` |
| `(3,2,2)` | `-1` | `12` |

配分コードの named controls と端点も再実行した。これらの有限検証は計算や
写像の取り違えを点検するもので、一般の `n,b,c` の証明の代用ではない。

[元の full tangent による重点検証](controls/receivers/README.md) は、同じ整数因子を
二つの素数 `1009`, `1013` で調べ、root でも再実行した。
`(b,c,t,Emax)=(4,4,6,0),(5,4,6,0),(11,11,15,6)` で、それぞれ
`48`, `60`, `345,348,351,354,357,360,363` の rank を得た。
全6 systems・18 prefixes が一致し、因子の引き直しは行っていない。
実際の三種類の tangent arms を冗長方向も含めて全て生成している。

今回の記録によって、`t=3n` では従属列の問題を実際の写像のまま扱える。
元の全パラメータの証明には、残る点数の剰余・予算を満たす構成と、その構成が与える
mixed-arm injection または collision transfer を一様に証明する必要がある。
`t` が三の倍数でない高密度帯を式 (1) だけで埋めたともしていない。
この turn では active Lean source や公式提出を変更しておらず、幾何の完全な Lean
検証や元予想の完成を報告しない。

`dependent/RHO_H_WORKING_SUPPLEMENT.md` は正の relation-kernel 残余と
追加の actual evaluations に関する補足作業メモとして保存した。
最終独立レビュー前であり、式 (1)–(7)、元の予想への帰結、主証明の依存先にはしていない。
