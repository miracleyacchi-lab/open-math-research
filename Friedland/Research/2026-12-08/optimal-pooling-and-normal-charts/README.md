# Friedland 継続研究：最適な外部腕の配分と実際の normal chart

2026-12-08 JST。**原予想と割当 square parent は未解決。** 今回は既存の全履歴索引を照合したうえで、任意サイズに対する二つの幾何補題、donor の全整数変数を消去する公式、および次元割当だけでは足りないことを示す一般定理を得た。幾何の証明は論文形式で記述し、独立した記号的レビューと厳密な計算による照合を付けた。新しい幾何部分を Lean で検証したとは主張しない。

## 1. 対象と、既存成果の引継ぎ

Friedland の Conjecture 5.1 は、複素数体上で

\[
3\le a\le b\le c\le(a-1)(b-1),\qquad
(a,b,c)\ne(3,2s+1,2s+1)
\]

ならば

\[
\operatorname{grank}_{\mathbb C}(a,b,c)
=\left\lceil\frac{abc}{a+b+c-2}\right\rceil
\]

という主張である。generic rank は非空 Zariski 開集合上のランクであり、すべてのテンソルの最大ランクとは異なる。境界 \(c=(a-1)(b-1)\) は原論文 (5.11) で既知。一次資料は [Friedland, arXiv:0805.3777v5](https://arxiv.org/pdf/0805.3777)。

継続対象は `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`。固定した公式ソースの Git blob は `bc73a94c5ea4f7cc354ad490763be63b21276e26`。その square 範囲と既存の除外条件を保持し、

\[
N=am^2,\qquad r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil
\]

個ちょうどの実際の点で元の三腕接空間が全体を張ることを目標とする。固定した因子が先に存在し、その後に任意のテンソル \(T\) が来る量化順序を保つ。

既存記録では全偶数 \(a\ge4\)、小さい奇数軸 \(7,9,11,13\)、多数の帯域・剰余条件が扱われている。各結果の論文証明・厳密計算・Lean・公式受理の状態は別々に保持する。今回見つかった完成済みの未反映パッケージ [uniform-collision-receivers](../uniform-collision-receivers/README.md) も原文のまま保存した。同パッケージの

\[
a\ge257\text{ が奇数},\qquad
m\ge\left\lceil\frac{11a^2}{14}+10a+600\right\rceil
\]

という両偶奇の十分条件、および五つの first slices の partial tangent 定理は**先行成果**であり、以下の新規成果には数えない。その保存整合検査も再実行して PASS を確認した。これは過去の幾何や Lean を今回すべて再実行したという意味ではない。

履歴基準は `92cfeb06a45f9012445cc0b36f3b261a6b75b287`。334 個の ledger 見出し、1,187 個の固有 Markdown 参照先、1,322 個の archived path に対応する 1,105 個の固有本文、41 個の会話カタログ blob を照合し、保存された SHA-256・Git blob・バイト数の不一致はなかった。[履歴索引](history/HISTORY_INDEX.md)、[整合結果](history/HISTORY_INTEGRITY.json)、[全原本の識別子](history/ARCHIVE_SOURCE_IDENTITIES.json) を保存している。これは索引全件の整合監査であり、1,105 本の証明の独立再証明や世界の全研究の網羅を意味しない。

## 2. 新定理：追加の外部腕を使った最小ペア数

完全な証明は [tagged/PROOF.md](tagged/PROOF.md)。第一因子が三次元の局所問題を考える。own point は元の三腕すべてを持つ点、external first-only arm は \(A\otimes y_i\otimes z_i\) だけを供給する点である。conormal は、これらの部分空間をすべて消す線形形式の空間とする。

整数 \(v\ge1\)、\(3\mid m\)、\(m\ge6v\) に対し

\[
t=m+v,\quad E_0=\frac{m(m+2-2v)}3-(m+v),\quad e\ge0
\]

と置く。\(t\) 個の own points と \(E_0+e\) 本の外部腕の generic conormal 次元は正確に

\[
\boxed{[2v-3e]_+}.
\]

外部ラベルの互いに交わらないペア \((i_j,k_j)\) 一組から、同じ実際の \(u_j\in A\) を使って

\[
F(u_j,y_{i_j},z_{k_j})=F(u_j,y_{k_j},z_{i_j})=0
\]

という二本の式を作る。この interface で残余を消すための最小ペア数は

\[
\boxed{w=\max\{0,v-\lfloor3e/2\rfloor\}
=\left\lceil[2v-3e]_+/2\right\rceil}.
\]

任意に指定した \(w\) 個の disjoint pairs について、実際の因子の非空開集合上で達成する。固定済みの過去の数値因子をどんな場合でも延長できる、という強い量化は含まない。

### 証明の中心

既存の幅六の anchor 一つは二次元 kernel \(K_i\) を残し、一つの実際の長因子の対から得る評価 \(L_i:K_i\to\mathbb C^3\) は単射になる。像は二平面である。三つの anchor に対して、長因子を

\[
(b_1+b_2,c_1+c_2),\qquad(b_2+b_3,c_2+c_3)
\]

とする二本の外部腕を置く。先に cross sectors を埋めてあるので、残余上の式は

\[
L_1(F_1)+L_2(F_2)=0,\qquad L_2(F_2)+L_3(F_3)=0
\]

となる。同一の \(L_2\) が共有されている。三平面の共通部分を零にすると二本の腕で六次元全部を消せる。

\(e\) が奇数の場合の最後の一本は二つの anchor にまたがらせる。二平面の和が三次元なので核は一次元であり、この核の各 anchor への射影は単射になる。一方の anchor の一つの既存 tagged pair がその線を消す。この構成により切上げの損失も正確に扱える。

下界は特殊化に依存しない。任意の実際の因子で

\[
\dim K\ge[3m^2-(m+v)(2m+1)-3(E_0+e)]_+=[2v-3e]_+
\]

であり、一組の pair は高々二本の条件しか与えない。実際の構成がこの下界を達成するため、次元とペア数の両方が最適である。[下界・ラベル量化の追加レビュー](reviews/TAGGED_LOWER_BOUND_AND_LABEL_REVIEW.md) も参照。

## 3. 新定理：donor の整数変数を全て消去する

ペアを作って receiver へ渡す第一因子二次元の群を donor と呼ぶ。\(a=3G+2D\) と分割し、receiver ごとに \(v_g\) を選ぶ。\(r\) を元の点数、\(H=m^2-r\)、\(h=m-1\)、

\[
T=r-\sum_g(m+v_g),\quad
e_g=r-\frac{m(m+2-2v_g)}3,\quad
W=\sum_g\left\lceil[2v_g-3e_g]_+/2\right\rceil
\]

とする。receiver は \(3\mid m\)、\(m\ge6v_g\)、\(e_g\ge0\) を満たす必要がある。

donor の点数 \(t_i\) と供給ペア数 \(p_i\) は

\[
2\le p_i,\qquad2p_i\le t_i\le m,\qquad
p_i\le ht_i-H,\qquad\sum_i t_i=T
\]

を満たす。この全変数を [DONOR_CAPACITY.md](tagged/DONOR_CAPACITY.md) で正確に消去した。定義は

\[
\tau=\max\left(4,\left\lceil\frac{H+2}{h}\right\rceil\right),\quad
p_0=\min(\lfloor\tau/2\rfloor,h\tau-H),\quad
\delta=\lfloor\tau/2\rfloor-p_0.
\]

\(\tau>m\) または \(T\notin[D\tau,Dm]\) なら、この構成の donor 条件は実行不能。実行可能な場合、\(n\ell\le S\le nu\) に対して

\[
F(n,S,\ell,u)=\frac{S-o}{2},\quad
o=\max\{S\bmod2,\ n(\ell+(\ell\bmod2))-S,\ S-n(u-(u\bmod2)),\ 0\}
\]

と置く。これは \(n\) 個の区間内整数で和 \(S\) を保つときの \(\sum\lfloor t_i/2\rfloor\) の最大値である。\(F(0,0,\ell,u)=0\) とする。

最大供給数は

\[
\boxed{P_{\max}=F(D,T,\tau,m)\quad(\delta=0)}
\]

であり、\(\delta>0\) では

\[
j=\min(D,T-D\tau),\quad Q=T-(D-j)\tau,
\]

\[
\boxed{P_{\max}=(D-j)p_0+F(j,Q,\tau+1,m)}
\]

となる。\(j=0\) は \(Dp_0\) と読む。\(t=\tau\) だけが容量の不足を持ち得ることと、一点の交換で活性 donor を増やしても供給を減らさないことから証明する。最適な実際の整数配分も構成できる。

したがって、指定された receiver 配分に対する donor 条件は、実行可能区間と

\[
\boxed{P_{\max}\ge W}
\]

だけになる。これはこの構成の条件に関する必要十分性であり、generic rank に関する必要性ではない。条件が通れば、既存の実際の collision transfer と今回の定理から、元の三腕を持つ \(r\) 点の全射性が従う。\(r\) が critical ceiling なら元の generic rank の結論になる。

## 4. 新定理：共有因子を保つ projected-normal map の像次元

完全な証明は [normal/PROOF.md §11](normal/PROOF.md)。\(p,k\ge1\)、\(q\ge w\ge2\)、\(d=p+q\)、\(\dim A=d\)、\(\dim B=k+w\)、\(t=dw-q\) とする。generic な実際の \(t\) 個の rank-one pairs が張る空間を \(P\) とし、generic な \(y_*\) を固定する。

残余次元と評価ランクが \(q\) になる開集合上の有理写像

\[
\Psi:\operatorname{Gr}(k,B)\dashrightarrow\operatorname{Gr}(q,A^*),
\quad Y\longmapsto\operatorname{ev}_{y_*}((P+A\otimes Y)^\perp)
\]

について、新しい一般定理は

\[
\boxed{q-\gcd(q,w)\le w(w-2)
\quad\Longrightarrow\quad\dim\overline{\operatorname{im}\Psi}=\min(kw,pq)}.
\]

これは全ての \(p,k\) に成り立つ。例えば \(w=3\) なら \(q=3,4,6\)、\(w=4\) なら \(4\le q\le10\) と \(q=12\) を同時に扱う。\(w\ge3\) では \(w\le q\le w(w-2)+1\) の全区間と \(q=w\ell\)、\(1\le\ell\le w-1\) を含む。

実際の rank-one basis の消滅式を微分し、零和の lift を選ぶと、行が共通の normal form を保ったまま

\[
D_{\alpha j}=\ell_\alpha\otimes v_{\alpha j},\qquad v_{\alpha j}\in U_j,
\qquad\dim U_j\le w-1
\]

として任意に実現できる。\(\ell_\alpha\) には一つの Vandermonde 配列を使う。\(pq\) 個の行を順に幅 \(w\) の slot へ置くと、上記の gcd 条件により各 root が使う slot は高々 \(w-1\) 個になる。各 slot の normal index は重ならず、Vandermonde 独立性により \(\min(kw,pq)\) 本が同時に独立になる。

これは同じ実際の因子配置における一つの非零小行列式の構成であり、個別に存在する抽象的な normal spaces を自由に取り替えてはいない。固定 pairs の量化は小行列式の chart 変数に関する非零係数から従う。\(kw\ge pq\) のときは支配性を与えるが、この補題の前後に必要な tensor allocation の仮定は別途保持する。

## 5. 新しい診断：全ての部分集合 cut が通っても足りない

[cuts/PROOF.md](cuts/PROOF.md) は、全ての \(3\le a\le m\) の critical ceiling において、ラベル部分集合の正確な generic 容量を用いた割当 cut が、整数として全て同時に実行可能であることを証明する。

これは元の接空間の独立性の十分条件ではない。既知の例外 \((3,2s+1,2s+1)\) も全 cut を通るが、その generic rank は ceiling より一つ大きい。したがって cut を追加確認するだけで全予想を閉じる方針は成立しない。

同じノートで実際の接空間小行列式を star quiver の Hom 核に同定した。全ての部分空間に対する semistability は行列ブロックによる拡大の証明を与えるが、元の scalar 因子の小行列式には、その特定の実際の表現での飽和性がさらに必要である。任意の一般的な部分空間配置への置換はしない。\(a\ge5\) の当該表現では tame quotient の既知定理を自動適用できないことも証明した。関連する飽和定理は [Chindris](https://arxiv.org/pdf/0708.3413)、[Chindris–Kline](https://arxiv.org/pdf/2008.13648) に明示的に依存する。

## 6. 検証結果と再現

| 対象 | 実行した照合 | 証明との関係 |
|---|---|---|
| 新しい receiver | 同じ整数因子を GF(1009), GF(1013) で使用。三 anchor、六 ordered cross sectors、odd-e の一次元核と tag を確認 | 任意 \(v,e\) の証明の転記照合 |
| 元の行列 | \((3,18,18)\)、own 21 点と外部 65 腕の未縮約 \(1014\times972\) 行列で rank 972 | GF(1009) の明示的な非零 minor control |
| donor 公式 | parity DP 3,159 件、元の容量条件の別 DP 1,613,100 件 | 交換・偶奇の一般証明を補助 |
| normal map | 決定的な元の微分系 96 件と有理数体上の 4 件。導出前の系と指定 slot 行列が全成分一致 | 小さい有限例から一般化していない |
| cut / quiver | critical 算術 33,226 件、全 subset 容量を確認する flow 175 件、例外算術 500 件、実際の Hom 核 8 件 | 一般の flow・Hom 証明を補助 |

normal の補助的な汎用係数実験には GF(1013) の一つの rank-drop 特殊化があった。実際の微分式との成分一致は通っている。その失敗を [verification_general_observed.json](normal/verification_general_observed.json) に保持した。定理の証明と主検証は、その実験とは独立な決定的構成である。

以下をこのディレクトリで実行する。Python 3、NumPy、SymPy を用いる。`verify_bundle.py` はファイルとレビューの整合を検査するもので、幾何の証明を機械的に検証するものではない。

```bash
python3 verify_bundle.py
OPENBLAS_NUM_THREADS=1 python3 tagged/verify.py --dense
python3 tagged/capacity_check.py
python3 normal/verify_pooling.py
python3 cuts/verify.py
```

各照合スクリプトは同じディレクトリの JSON を更新する。経過時間などが変われば保存時の manifest と異なるため、再実行は別の checkout で行うと原本の照合を保てる。補助実験 `normal/verify_general.py` は既知の rank-drop 記録を含むため、成功必須の bundle gate には含めない。

## 7. 残っている証明責務

今回の結果は指定された仮定の下での一般定理である。未解決の全ての奇数 \(a\)・全幅 \(m\) に対して receiver 分割が存在し、上記の最大供給条件を通るという定理はまだない。特に \(3\mid m\)、\(m\ge6v_g\)、\(e_g\ge0\) の制約と、残る小・中幅の領域を解消する必要がある。

normal map も gcd 条件の外を全て閉じてはいない。例えば \((w,q)=(3,5)\) の全 \(p,k\) は今回の主要定理の対象外である。また、像次元定理を原テンソルの任意配分へ接続する条件を証明しなければならない。

次の幾何的責務は、幅の剰余を扱う receiver を作り、各非例外の critical count に対して共通因子を保持する全体小行列式を構成することである。幾何全体の Lean 形式化と公式 checker の受理も別の未完了事項として残る。

## ファイル案内

- [主要文献と履歴の監査](HISTORY_AND_LITERATURE.md)
- [root による数学・量化レビュー](ROOT_REVIEW.md)
- [並行 exchange 研究の照合](CONCURRENT_RECONCILIATION.md)、[deletion reserve の追補](CONCURRENT_DELETION_ADDENDUM.md)、[最新の protected-pair 改良](CONCURRENT_LATEST.md)
- [receiver の独立レビュー](reviews/EXTRA_ARMS_UNIFORM_PROOF_REVIEW.md)
- [donor 容量公式の独立レビュー](reviews/DONOR_CAPACITY_UNIFORM_PROOF_REVIEW.md)
- [normal map の独立レビュー](reviews/NORMAL_CHART_UNIFORM_PROOF_REVIEW.md)
- [整合検査結果](BUNDLE_VERIFICATION.json)

今回の結果の worldwide novelty、原予想の完成、全アーカイブの再証明、幾何の Lean 完成は主張しない。過去の成果と失敗記録を保持したまま、上記の具体的な証明責務を減らした継続研究である。
