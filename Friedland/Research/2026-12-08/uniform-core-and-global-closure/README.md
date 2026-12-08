# 三次元補助系の一様完成と、全形式に残る条件

2026-12-08 JST。開始時の公開版は `19453925`。並行更新 `5e1ce65`、`09972a0`、公開直前の `cc6fc64` を取り込み、one-sided seed descent、Erdos 研究、旧履歴の保全記録を維持した。

**Friedland 予想 5.1 の完全証明には到達していない。** 今回は、前回残した三次元補助系について、支持を小さい cycle の直和に変更することで全サイズの構成を証明した。さらに、任意の臨界形式に対する整数配置と局所階数を証明し、全体を完成するために残る実際の写像を特定した。小さい独立 cluster の貼り合わせだけでは全形式を覆えないことも証明した。

以下の区別を維持する。

| 主張 | 今回の状態 |
| --- | --- |
| 対象族の全 s≥3 に対応する三次元補助系の存在 | 証明済み。サイズ 3・4・5 の cluster と一般の二列拡張を使用 |
| 元の一つの長い cycle に固定した全サイズの非零行列式 | 未証明。今回の存在証明は支持配置を変更する |
| 偶数 a≥6 の (a,2a−1,3a) で、最小軸の最適 mixed 構成 | 証明済み。mixed 点 a/2 個、各点の支持はちょうど三平面 |
| 上記の族の generic rank の新規決定 | その主張はしない。既存の最大軸 triple 分割でも決定済み |
| 全臨界形式の整数配分と局所残余次元 | 証明済み |
| 全臨界形式の残余 mixed 写像の単射性 | 未証明 |
| 全 Friedland 予想、幾何部分の Lean 検証、公式受理 | 今回の成果には含まれない |

## 1. 対象と「完全証明」に必要な条件

複素数体上のテンソル階数は、テンソルを単純テンソルの和として表す最小項数である。generic rank は、空でない Zariski 開集合上で取る階数であり、全ての個々のテンソルの階数が同じという意味ではない。

対象は Friedland [1] の Conjecture 5.1：

\[
3\le a\le b\le c\le(a-1)(b-1),\qquad
(a,b,c)\ne(3,2h+1,2h+1)
\]

に対し、

\[
\operatorname{grank}_{\mathbb C}(a,b,c)
=r:=\left\lceil\frac{abc}{a+b+c-2}\right\rceil.
\]

定義域を \((\mathbb C^a\times\mathbb C^b\times\mathbb C^c)^r\) とする写像

\[
\Psi_r((x_j,y_j,z_j)_j)=\sum_{j=1}^r x_j\otimes y_j\otimes z_j
\]

の微分像は、各ラベルの**同じ三因子**から作る

\[
\sum_{j=1}^r\left(
 A\otimes y_j\otimes z_j
 +x_j\otimes B\otimes z_j
 +x_j\otimes y_j\otimes C\right)
\tag{1}
\]

である。この接空間の式は AOP [2, Lemma 2.2] と一致する。

一つの単純テンソルの錐の次元は \(D=a+b+c-2\)。従って \((r-1)D<abc\) から generic rank ≥r が従う。逆向きには、(1) が全空間を張る**一つの実際の因子配置**を全ての許容三つ組に対して与えればよい。微分の全射性から \(\Psi_r\) は dominant になり、その構成可能な像は空でない開集合を含む。その開集合では rank ≤r となり、下界と合わせて等号を得る。

独立な架空の行列を各接空間項に代入したり、行数と列数が一致しただけで行列式を非零としたりすることは、この条件の証明にはならない。

## 2. 今回完成した一様構成

### 2.1 二列拡張の完全な局所計算

\(A=\bigoplus_{i=1}^g U_i\)、\(\dim U_i=2\)、\(\dim D=3\) とする。pure は第一因子が一つの平面に属する点、mixed は複数平面に成分を持つ点、full は三つの接空間腕を全て使う点を指す。各平面に一つの pure full 点、合計 g 個の mixed full 点、各平面 q 個の第三腕だけを持つ対、E 個の第一腕だけを持つ対を用意する。mixed 支持にはラベルと平面の完全マッチングがあるとする。

この実際の腕の系が全空間を張るなら、

\[
(\dim B,q,E)\longmapsto(\dim B+2,q+2,E+1)
\tag{2}
\]

によっても全空間を張る。full 点数とその第一因子の許容支持は変えない。

証明するには \(B_{\rm new}=B\oplus\langle f_0,f_1\rangle\) とし、旧第二因子を B に入れる。各平面の基底を \(u_0,u_1\)、第三空間の基底を \(e_0,e_1,e_2\) として、新しい部分に次の腕を取る。

| 腕 | 因子 |
| --- | --- |
| 新しい第三腕二つ | \(u_1\otimes f_0\otimes D\)、\((-u_0+u_1)\otimes f_1\otimes D\) |
| 旧 pure 点の第二腕 | \(u_0\otimes\langle f_0,f_1\rangle\otimes e_0\) |
| マッチした旧 mixed 点の第二腕 | \((u_0+u_1)\otimes\langle f_0,f_1\rangle\otimes e_1\) |
| 新しい一ラベルの第一腕 | \(A\otimes(f_0+f_1)\otimes e_2\) |

最初の二つの第三腕を消す線形汎関数は、各平面で

\[
Q=(1,0)\otimes f_0^*\otimes\eta_0
 +(1,1)\otimes f_1^*\otimes\eta_1
\]

となる。pure 第二腕から \(\eta_0(e_0)=\eta_1(e_0)=0\)。共有する一つの第一腕から、\((1,0),(1,1)\) が独立なので \(\eta_0(e_2)=\eta_1(e_2)=0\)。mixed 第二腕から

\[
\eta_0(e_1)=0,\qquad 2\eta_1(e_1)=0.
\]

従って Q=0。新しい部分は全て張られる。一平面の整数行列は 12×12、指定した列順序で行列式は −2 である。

この特殊化で旧部分も同時に張られると仮定してはいない。旧部分の非零小行列式と新部分の非零小行列式を、旧 full 点の第一・第三因子を共有した**同一の既約パラメータ空間**上の多項式として扱う。その積は非零なので両方を満たす因子が存在する。mixed の他の許容成分を非零にする条件も、同じ開集合の積に追加できる。これが共有因子に関する整合性を保証する。

### 2.2 三つの厳密な基底から任意の大きさへ

固定基底は次の三つだけである。全て同じ整数因子を二つの素数で検証し、rank に応じた選び直しはしていない。

| 平面数 g | 補助系の寸法 | full 点 | 第三腕だけの対 | 全階数 | 選択小行列式 mod 1009 / 1013 |
| ---: | --- | ---: | ---: | ---: | --- |
| 3 | 6×11×3 | 6 | 30 | 198 | 222 / 72 |
| 4 | 8×15×3 | 8 | 56 | 360 | 289 / 374 |
| 5 | 10×19×3 | 10 | 90 | 570 | 357 / 436 |

有限体上で非零の整数小行列式は複素数上でも非零である。独立した二種類の行列組立・消去で同じ因子と全階数を確認した。

任意の \(s\ge3\) は 3,4,5 の和に書ける。大きさ g の cluster ごとに (2) を \(2(s-g)\) 回適用すると、

\[
\dim B=4s-1,\quad q=4s-2,\quad E=2(s-g).
\]

E は他の cluster の full 点数そのものである。他の cluster の full 点が持つ第一腕を、同じ第二・第三因子のまま使う。各 cluster の局所因子への射影は全射であり、局所小行列式の積で全 cluster の同時成立が従う。

既存の通常セルの証明は、「一つの mixed 点が三つの異なる平面に接続し、各平面に三つの mixed 点が接続する」ことだけを用いる。この条件はサイズ 3,4,5 の cycle の直和でも成立する。したがって補助系を元のセル分割へ戻せる。

**結論。** 全ての偶数 \(a=2s\ge6\) で、

\[
(a,b,c)=(a,2a-1,3a),\qquad r=a^2
\]

の元の r 点の接空間を全空間にできる。各二次元平面に \(2a-1\) 個の pure 点、mixed 点はちょうど a/2 個で、各 mixed 点は三平面支持である。元の点は増やしていない。

### 2.3 同じ構成クラスでの最適性

\(L=5a-3\) とすると、既存の正確な局所定理から一平面の部分系が最大階数を取る開集合上での余次元は

\[
F_2(t;r)=
\begin{cases}
L(2a-t),&0\le t\le2a-1,\\
2a,&t=2a,\\
0,&t\ge2a+1.
\end{cases}
\]

これは離散凸関数である。k≤s 個の mixed 点を残す配置を最適化すると、部分系の余次元は少なくとも

\[
\delta_{\min}(k)=a^2+(3a-3)k.
\]

mixed の未使用の二腕が追加できる次元は高々 kL なので、最終余次元は

\[
\operatorname{corank}\ge2a(s-k).
\]

よって k≥s が必要。k=s で全階数にするには凸性の等号条件から各平面の pure 数が \(2a-1\) に揃い、既存の支持容量定理によって各 mixed 点に少なくとも三平面の支持が必要となる。今回の構成は両方の下界を達成する。

完全な証明と基底の再現コードは [core/PROOF.md](core/PROOF.md)、独立監査は [GROWTH_AND_GLUING_INDEPENDENT_AUDIT.md](literature/GROWTH_AND_GLUING_INDEPENDENT_AUDIT.md) にある。

## 3. 任意の三つ組について証明した整数配置

今度は最大軸 c を分割し、他の二軸を a,b とする。記号を

\[
L=a+b-2,\quad H=ab-r,\quad \sigma=r(a+b+c-2)-abc,
\quad r=cq+R,\quad0\le R<c,
\]

\[
\eta=c\bmod2,\quad p=(c-3\eta)/2,\quad
\varepsilon=\lfloor2R/c\rfloor
\]

と置く。p 個の二次元平面には各 \(t_2=2q+\varepsilon\) 個の pure 点、c が奇数なら一つの三次元ブロックには \(t_3=3q\) 個の pure 点を置く。残りを

\[
k=R-p\varepsilon
\]

個の mixed 点とする。

全ての許容形式で q≥1、2≤t₂≤a、a≥2q+1、0≤k≤⌈c/2⌉ が成立し、引用する局所 pair/triple 定理の仮定を満たす。全 r 点の第一腕と pure 点の全腕を数えた実際の部分系について、共通の非零小行列式の開集合上での正確な余次元は

\[
\delta=p[2H-Lt_2]_++\eta[3H-3Lq]_+\le kL.
\tag{3}
\]

この不等式は有限例の観察ではなく、全形式で証明した。各ブロックの寸法と点数を dᵢ,tᵢ とすると、\(\nu_i=d_ir/c-t_i\ge0\)、\(\sum_i\nu_i=k\) であり、

\[
[d_iH-Lt_i]_+=[L\nu_i-d_i\sigma/c]_+\le L\nu_i
\]

を足せばよい。整数範囲と局所定理の全仮定の確認は [global/PROOF.md](global/PROOF.md) §§1–2 にある。

## 4. 完全証明に残る実際の写像

部分系の余法線空間を \(K=\bigoplus_iK_i\) とする。mixed 第一因子を \(x_j=\sum_i x_{ji}\) と書くと、未使用の二腕による写像は

\[
\Phi_j((F_i)_i)=
\left(\sum_iF_i(x_{ji},-,z_j),
      \sum_iF_i(x_{ji},y_j,-)\right)
\in y_j^\perp\oplus z_j^\perp.
\tag{4}
\]

全ての Kᵢ は、この式に出る**同じ** yⱼ,zⱼ によって定義されている。この特定の配置から完全証明を得るには、全ての許容形式で、実際の因子を選んで \(\ker\Phi=0\) とできることを証明する必要がある。(3) は定義域の次元が終域以下であることしか示さない。別の配置による完全証明にも、この特定の単射性命題が必要だとは主張しない。

特に q=1、R<c/2 の場合、pure 第一因子は合計 c 本で、一般の c 本の基底を二つまたは三つずつまとめただけである。この範囲では (4) は元の問題を基底で正規化したものと同値であり、単に名前を変えることで難しい幾何部分が解決したわけではない。q≥2 では支持制約が加わるため、この特定配置の成功は元の予想から自動的には従わない。

## 5. 独立した小 cluster だけでは全形式を覆えない

完全な次元予算 r(a+b+c−2)=abc を満たす形式を考える。c 軸を寸法 dⱼ の cluster に分け、各点の第一因子が一つの cluster のみに属し、そこに tⱼ 個の full 点があるとする。全体の第一腕はその cluster へ高々 dⱼr 次元、内部の残り二腕は高々 tⱼL 次元を供給するので、

\[
t_jL\ge d_j(ab-r)
\]

が必要である。全 cluster で和を取ると等号が強制され、

\[
t_j=d_jr/c,\qquad \frac c{\gcd(c,r)}\mid d_j.
\tag{5}
\]

任意の整数 u≥2 に対して

\[
\ell=u^2-1,\quad p=u^2+u-1,\quad w=p^2-2u-2,
\]

\[
(a,b,c)=(up,up,\ell w),\qquad r=u^2w
\]

とすると、許容範囲と完全予算を満たし、三軸の分母はそれぞれ

\[
\left(\frac a{\gcd(a,r)},\frac b{\gcd(b,r)},\frac c{\gcd(c,r)}\right)
=(p,p,\ell).
\]

全て無限に大きくなる。従って、どの軸へ移っても、固定した最大寸法の独立 cluster の有限メニューだけでは全形式を扱えない。例えば u=4 では (76,76,5265)、r=5616、分母 (19,19,15) となり、寸法十以下の独立 cluster だけでは成功しない。

さらにこの族の二つの小さい軸では、非自明な独立 cluster 分割そのものが不可能である。内部点数 t、第一寸法 d、他軸 B,C の局所系で t<min(dB,C) とすると、own 第一・第二因子の積の張る空間 P と own 第三因子の張る空間 Z から、\(P^\perp\otimes Z^\perp\) は全 own 腕を消す。全階数に必要な (5) の局所均衡を課すと、外部第一腕を加えた後も、少なくとも

\[
(dB-t)(C-t)-d(r-t)
=t\{t-[(d-1)(B-1)+1]\}
\]

の余次元が残る。等号では完全予算の \(d(BC-r)=t(B+C-2)\) を使った。
この族で強制される proper cluster は d=jp、t=juw、1≤j≤u−1 であり、右の中括弧は

\[
up-j(u^2+u+1)-2\ge u^2-u-1>0.
\]

よって全階数にはならない。この結論は独立 cluster による構成の限界であり、テンソル予想への反例ではない。cluster をまたぐ mixed 点や、第一 cluster 自体を非有界に増やす方法はこの制限の外にある。

### 全階数の旧部分空間を固定する拡張にも障害がある

寸法 (A,B,C) の r 点の接空間が既に全空間を張っているとする。第二空間を B から B+h に増やし、旧 r 点の第二因子を旧 B に置いたまま K 点を追加する。追加点の第二因子は旧部分と新部分の両方に成分を持ってよい。

旧部分空間で割った商の寸法は hAC である。旧点からは第二腕だけが残り、高々 hr 次元。新点からは h×A×C の full tangent が各一つ残り、高々 K(A+C+h−2) 次元である。従って

\[
\operatorname{corank}\ge[hAC-hr-K(A+C+h-2)]_+.
\]

旧・新の予算余りを

\[
\sigma=r(A+B+C-2)-ABC\ge0,\qquad
\sigma'=(r+K)(A+B+C+h-2)-A(B+h)C
\]

と書けば、この下界は正確に

\[
\boxed{[KB+\sigma-\sigma']_+}
\]

となる。新形式が完全予算 \(\sigma'=0\)、K>0 なら必ず正であり、この拡張は不可能である。新しい点の旧 B 方向への変化が、既に張られた旧部分空間と重なるためである。

h=2、2≤K≤min(A,C) では、旧点も full-span 開集合の中で動かす一般配置について、既存 pair 定理がこの下界との等号まで与える。例えば 6×8×6、r=16 から 6×10×6、r=18 へのこの拡張には、少なくとも 16 の余次元が残る。特定の固定した旧配置で常に下界が達成されるとは主張しない。

一方、補助系の成長 (2) 自体は第三寸法 ν≥2 に一般化でき、追加する第一腕ラベルを ν−2 個にすれば成立する。補助系の成立と、元の最適点数での全形式への適用を区別する必要がある。詳細は [GLOBAL_GROWTH_LIMITS.md](core/GLOBAL_GROWTH_LIMITS.md) にある。

## 6. 文献と既存研究との照合範囲

今回直接依存する pair/triple 定理、通常セルの証明、支持容量定理、共有因子の議論を読み合わせた。保持されている全研究履歴の全証明を再証明した、あるいは関連文献を完全に網羅したという主張はしない。直接依存ファイルの hash は `MANIFEST.json` に記録する。

公開前に並行して追加された [one-sided seed descent](../one-sided-seed-descent/PROOF.md) も読んだ。この方法は、より小さい実際の full seed と正確な two-arm 条件が満たされれば、任意の点数の丸めを含む貼り合わせを与える。第一部分空間も増やせるため、今回の固定 cluster の障害と矛盾しない。小さい seed 全ての幾何が証明されたわけではなく、全域の逆向き帰納は同資料でも未完成と明記されている。その並行成果や既存の Lean ソースは変更しない。

1. Shmuel Friedland, *On the generic and typical ranks of 3-tensors*, [arXiv:0805.3777v5](https://arxiv.org/html/0805.3777v5), Conjecture 5.1、式 (5.11)。元の対象と既知の境界を確認。
2. Hirotachi Abo, Giorgio Ottaviani, Chris Peterson, *Induction for secant varieties of Segre varieties*, [arXiv:math/0607191v3](https://arxiv.org/html/math/0607191v3), Lemma 2.2、Definition 3.2、Theorems 3.4–3.5。partial tangent を使う帰納法には、分割した命題と abundance 条件の成立が必要。
3. Wojciech Bruzda, Shmuel Friedland, Karol Życzkowski, *Rank of a tensor and quantum entanglement*, [arXiv:1912.06854v4](https://arxiv.org/html/1912.06854v4), Conjecture 4.12。同じ generic rank の一般主張が予想として記載されている。
4. Jakub Jagiełła, Joachim Jelisiejew, *Unrestrictions and concise secant varieties*, [arXiv:2604.24879v3](https://arxiv.org/html/2604.24879v3), §1.5.2、Lemma 4.22。一般の Segre 非欠損性について未解決と記す。Lemma 4.22 は m<⌊N/D⌋ を仮定し、臨界値 ⌈N/D⌉ の証明を与えない。
5. Fatemeh Mohammadi, Jessica Sidman, Louis Theran, *Terracini matroids: algebraic matroids of secants and embedded joins*, [arXiv:2511.03389v2](https://arxiv.org/html/2511.03389v2), Theorem 3.3。matroid union と一致するには対応する射影 join の非欠損性が必要であり、今回の独立性を数え上げだけから保証しない。
6. James Cruickshank, Fatemeh Mohammadi, Anthony Nixon, Shin-ichi Tanigawa, *Identifiability of points and rigidity of hypergraphs under algebraic constraints*, [JLMS, DOI 10.1112/jlms.70633](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70633), §6。rigidity による定式化と一般分類の課題を確認。

より強い「全ての割線次数での非欠損性分類」が未解決という記述だけから、弱い臨界 rank 予想が未解決だと論理的に結論してはいけない。今回は対象を絞った一次資料検索で全形式の解決定理を見つけておらず、この研究内でも (4) の一般単射性を証明していない。定理の仮定と適用範囲の詳しい比較は [GLOBAL_FORMULATION_AND_CURRENT_SOURCES.md](literature/GLOBAL_FORMULATION_AND_CURRENT_SOURCES.md) にある。

## 7. 再現・検証記録

- `core/verify.py`：三つの固定基底の literal な腕の組立、有限体上の消去、非零小行列式、整数拡張 tile の行列式。
- `verify_bases.py`：以前から保持する独立 scalar-loop 組立と逆順消去を利用し、同じ整数因子で三基底を再検証。
- `global/canonical_check.py`：q≥2 の八形式、二つの除外例について、固定因子を二素数で検査。これは一般単射性の証明ではない。
- `BASE_VERIFICATION.json`、`core/VERIFICATION.json`、`global/CANONICAL_CHECK.json`：小さい結果記録。大きい行列や中間消去結果は保存しない。

基底の無限への拡張は §§2.1–2.2 の一般証明に依拠する。有限体実験だけを任意のサイズへ外挿していない。全予想を完成するには、§4 の同じ実際の因子を用いた一般単射性、またはそれを置き換える全形式の接空間構成が必要である。
