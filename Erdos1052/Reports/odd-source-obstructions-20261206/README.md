# Erdős #1052 — source 指数の奇数部分に対する排除証明を円分因子へ集約する

<!-- completion-audit-20261207:retained-source-status -->
> **2026-12-07 JST 追記 — 完全な E への延長は排除済み。** 本文で保持した指数 a=2,173,610 は、過去の global-followup Theorem A と小指数 e=1,2 の検討を統合すると、どの正整数 e に対しても完全な積の等式 E を満たせません。a≡10 (mod 20) から 41|2^a+1 が従い、全 E における 41 の排除と矛盾します。局所経路の成立や、二進 source 全体の ordinary admissibility の未判定という本文の局所検査記録は維持します。[証明と独立再検算](../completion-audit-20261207/GLOBAL_41_COROLLARY.md)。H2 全体と原問題の解決は主張していません。
<!-- completion-audit-20261207:retained-source-status:end -->

2026-12-06 JST。数学的証明と整数・有理数による検算。**H2 と Erdős #1052 全体は未解決。新しい Lean 検証は行っていない。**

今回の主結果は、固定した二進部分のもとで、全 source の供給条件を正確に判定する仕組みと、違反を示すために必要な円分因子の個数上界である。既存の一意供給原理を使う整理であり、指数そのものの新しい上界とは区別する。

## 1. 継続した問題と定義

対象は

\[
N=2^a5^e\prod_{p\in P}p
\]

という形の unitary perfect number。a,e≥1 とし、P は 2,5 以外の相異なる素数の有限集合である。その条件は正確に

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

通常素数とは 2,5 以外の素数をいう。右辺では各通常素数の指数が一なので、左辺の source（2^a+1 と 5^e+1）と各行 p+1 を合わせた供給も一度でなければならない。

正整数 T の通常素因数から出発し、含まれた p について p+1 の通常素因数をすべて加える。その有限の下降閉包を C(T) とする。同じ頂点を再発見しても、その行 p+1 を二度展開しない。各 q∈C(T) に対する

\[
v_q(T)+\sum_{p\in C(T)}v_q(p+1)=1
\]

が成り立つときに、通常素数の供給が適格と呼ぶ。これは source 全体の必要条件であり、(E) のすべての付値条件を満たすこととは異なる。

H2 の原定義は TARGET_H2.txt に保存した。**e は偶数も含み、e≥41、e が奇数なら e≡1 mod 6**である。その他の剰余条件も変更していない。

## 2. 全 source を円分因子に分けた正確な判定

\[
a=bu,\qquad b=2^k,\quad u\text{ は正の奇数}
\]

と書く。奇数 d ごとに

\[
Q_d=\Phi_{2bd}(2),\qquad C_d=C(Q_d)
\]

を定めると、

\[
2^{bu}+1=\prod_{d\mid u}Q_d
\]

である。ここで検査すべきものは **u の約数すべて**であって、選んだ一つの大きい根や最上位の円分因子だけではない。

**全 source の通常素数供給が適格であるための必要十分条件は、各 Q_d が単独で適格であり、異なる d,f について C_d と C_f が交わらないことである。**

理由は次のとおり。二つの閉包が交わるなら、最大の共通頂点 q を取る。両方で q を供給する親が同じなら、その親は q より大きい共通頂点になって矛盾する。したがって q は、二つの source 出現、source と親、または異なる二つの親から二度供給される。逆に閉包が互いに素なら、単独で一度だった供給は合体後も一度である。

固定した五進側の森 D_5 がある場合は、各 C_d が D_5 と交わらない条件も加える。この背景との衝突は、二進 source 単独の違反とは区別する。

候補となる円分因子の根が、最初から exact order 2bd を持つと仮定してはいけない。例として b=1 では

\[
Q_1=3,\qquad Q_3=3.
\]

Q_3 単独では適格でも、ord_3(2)=2 であり6ではない。全約数族を有効にすると、2^3+1=9 の重複が検出される。全 source の適格性が確認された段階では、既存の charged-order 論証どおり通常根の exact order が従う。

## 3. 違反の証拠に必要な円分因子の個数

適格な因子の非負整数重みを

\[
w_d=v_5(Q_d)+\sum_{p\in C_d}v_5(p+1)
\]

と置く。全約数族が適格なら

\[
X=\sum_{d\mid u}w_d.
\]

直接 source から来る v_5(Q_d) を落としてはいけない。Q_1=5 の通常閉包は空でも重みは一である。

**非負整数 B に対する予算 X≤B に違反するか、通常素数の供給に違反する場合、高々 max(2,B+1) 個の円分因子を選べば、その違反を示せる。**

| 違反の種類 | 必要な因子の個数 | 排除される奇数指数 |
|---|---:|---|
| 一つの因子内部の重複、または背景との衝突 | 1 | その index d の全奇数倍 |
| 二つの因子の下降閉包が交わる | 2 | lcm(d,f) の全奇数倍 |
| 5 の寄与が B を超える | 高々 B+1 | 選んだ index の lcm の全奇数倍 |

予算の場合は、正の整数重みを足して B を超えるまで選ぶ。一つにつき少なくとも一を使うため、高々 B+1 個で足りる。その lcm の倍数では、選択した因子がすべて現れる。追加の因子で供給が壊れればそこで排除でき、壊れなければ重みは加算されて予算を超えたままである。

この上界が制御するのは **選ぶ因子の個数**である。因子の index、素数の大きさ、経路長、証明書全体のビット数、禁止 index の総数の上界ではない。

具体例として b=2 では、

\[
Q_3=13,\quad C_3=\{13,7\},\qquad
Q_5=205,\quad C_5=\{41,3,7\}.
\]

両者は7で衝突するので a=30t（t は奇数）をすべて排除する。これは既出の13と41の衝突を、全円分因子の判定に組み込む例である。個別の a=6,10 の source は適格であり、単独の因子だけでは衝突を検出できない。

## 4. 既知の森から引き継ぐ指数条件

ord_p(2) が偶数のとき n(p)=ord_p(2)/2 と置く。

\[
p\mid2^a+1
\iff n(p)\mid a,\quad a/n(p)\text{ が奇数}.
\]

適格な既知 source の指数 a_0 を、a=a_0t（t は奇数）へ拡張する場合を考える。

- 既知の source 根 p について、p は t を割れない。割ると LTE により source の p の指数が二以上になる。
- 既知の内部頂点 q について、n(q) が a_0 と同じ二進部分を持つなら、
  \[
  \rho_q=\frac{n(q)}{\gcd(n(q),a_0)}>1
  \]
  は t を割れない。割ると、既存の親から供給されている q が source からも供給される。

したがって t=ell^j という奇素数の冪への拡張では、rho_q=ell^s という既知頂点があれば j≥s を一括して排除できる。この条件は、未知の新しい根による衝突まですべて検査するものではない。

局所的な検算例は

\[
5449+1=2\cdot5^2\cdot109,\quad
n(5449)=454,\quad n(109)=18.
\]

a=454·3^j では j≥2 になると109が二重に供給される。全 source の巨大な整数を因数分解せず、二つの素数の位数と一行の因数分解で証明できる。ただし a=454 自体の全 source が適格とは主張していない。

## 5. 有限の排除リストから指数上界が出ない理由

有限個の禁止奇約数 g_1,...,g_r があり、それらをすべて避ける u_0 があるとする。それらの積と互いに素な、大きい奇素数 ell を取れば、

\[
g_i\mid u_0\ell\quad\Longrightarrow\quad g_i\mid u_0
\]

なので、u_0 ell も同じ有限リストを通る。これはリストの限界を示す命題であり、通過した指数が実際の解になるという意味ではない。

さらに ell≡1 mod M と選べば、a_0 ell は a_0 と同じ剰余を保つ。H2 の a に関する既存の有限剰余条件には M=105·2^33 で十分である。そのような素数が無限にあることには Dirichlet の定理を使う。e を固定すれば e の剰余条件も変わらないが、これも (E) の解の構成ではない。

次に、既知 source 自体が適格で、背景を避け、X_0≤B を満たす場合を考える。ell を5、u_0、および全ての既知通常根より大きい素数に取る。この拡張では既知 source 根の付値と直接の5付値は変わらない。一方、新たに現れる通常根 p は

\[
p\ge2b\ell+1
\]

を満たす。新しい違反があれば、その根の少なくとも一つに由来する証拠が必要になる。**根が大きくても、その子孫は小さい既知頂点に戻り得る。** 全ての大きい拡張でその戻り、内部重複、または予算超過を強制できるかが残る問題である。

同じ葉が別の指数の因子に繰り返し現れると、それらを同時に載せる lcm 指数は排除できる。しかし個々の指数まで排除したことにはならない。この境界は先行 leaf-packet-attribution の未解決点を維持している。

## 6. 前回の大きい経路の追跡

前回、全 source を未判定とした

\[
199\to6520831\to13041661
\]

の最小 source 指数は

\[
a_*=2173610=2\cdot5\cdot217361.
\]

この source は41も根に持つため、41→{3,7} の木が同時に必要である。二つの既知の完全な部分木は互いに素で、その abundance は

\[
F_{\rm known}
=\frac{838860800}{534708101}.
\]

直接の5の指数二と、199+1=8·25 の寄与二から、まず X≥4 が必要になる。さらに (E) の厳密な恒等式から

\[
\frac{5^X}{2^{\lfloor\log_2(5^X)\rfloor}}
>F_{\rm known}
\]

が必要であり、X=4,5 はこれを満たさない。したがって **一般 (E) への完成には X≥6** が必要である。

また F_known>25/16 なので、正の分割 (1,1,X−2) の floor(log_2(5^x)) は繰り上がりなしで加算でき、既存の容量記号では **R_2(X)≥3** となる。

この局所結果を H2 の新しい数値下界とは扱わない。先行記録には H2 で X≥20 があり、その過去の有限検査は今回は再実行していない。先行 divisor-chain-cap にも、この指数の R_2(X)=2 を排除する結果がある。

有限の新因子探索でも、この a_* の全 source の棄却には至らなかった。未探索の因子・下降閉包が残り、**source 適格性、(E)、H2 の解であることは未確認**である。検査した素因数候補の範囲と実行記録は SOURCE_PROBE.md と source_probe_scan_receipt.json に分けて保存している。

## 7. 先行研究の確認と位置づけ

今回の関連履歴監査は、最新 main を固定して **19原典（18文書と1コード）を全文確認**した。台帳は最新内容と関連箇所を確認した。百万字を超える台帳の全行、全アーカイブの全証明を今回再証明したという意味ではない。取得一覧と Git blob は history-manifest.json にある。未回収の古い source-general 原本も監査に明記した。

| 先行研究 | 今回保持する内容 |
|---|---|
| Graham, 1989 | squarefree な奇数部分の分類。source から強制される子孫と二重供給による排除は既にここにある。 |
| DeBoer, 1993 | 2^m·3^2·s（s は奇数 squarefree、3 と互いに素）は90のみ。squarefree を越える研究が以前からあることを維持する。 |
| Hargrave, paper v2 / bundle v6, 2026-12-02 | 反復部分の小さい場合、固定 transfer の五進側、compactness・prime-chain の結果を先行として扱う。任意の5^eは未解決。著者報告の Lean 結果をこちらの独立 build と混同しない。 |
| 内部 source-order / divisor-chain / charged-order | 奇数倍への継承、実際の同一 source 内の互いに素性、exact order、条件付き指数上界を継承する。 |
| 内部 leaf-packet-attribution / stable-core | 別々の解で低い葉が再利用される可能性、動く祖先、共通の実 host の必要性を保持する。 |

今回明示した個数上界 max(2,B+1) は、調べた原典では同じ形の記述を確認していない。ただし既存の供給原理と整数重みを組み合わせた結果であり、包括的な新規性や世界初を主張しない。

## 8. 検証資料

主検算 audit.py は、同じ頂点の行を二重展開せず、source の multiplicity と実際の供給回数を数える独立実装である。

- 任意の円分因子部分集合 1,296 件。
- 全約数族と背景を合わせた判定 240 件。
- 予算判定 2,160 件、抽出した違反証拠 2,036 件。
- 証拠の奇数倍への継承 14,147 件。
- 円分因子の素数付値公式 2,040 件。
- 既知の (E) 三例と、背景とのみ衝突する境界例。

別実装は Python 標準ライブラリの整数演算と試し割りで、30個の不適格な全 source を高々二根の証拠へ圧縮し、300件の奇数倍と300件の既知境界条件を確認した。既知の適格な小 source では内部昇格条件が非空になる例は無かったため、その枝は5449→109という明示的な局所証拠で別に検査している。

さらに source_probe.py は、部分因数・経路だけによる証拠の検査、位数の二進部分が一致しない組の拒否、大きい経路の必要条件を扱う。有限範囲の計数は重複するため合計していない。全ての一般命題は PROOF.md の証明によるものであり、有限探索からの外挿ではない。

### 保存した主要ファイル

- PROOF.md — 一般定理と完全な証明。
- TARGET_H2.txt — 変更していない対象定義。
- HISTORY_AUDIT.md / history-manifest.json — 既存研究との照合。
- INDEPENDENT_REVIEW.md — 独立した数学レビューと拡張条件の証明。
- audit.py / audit-result.json — 主検算。
- independent_check.py / independent_check.json — 独立検算。
- SOURCE_PROBE.md / source_probe.py / source_probe.json — 実 source と未判定経路。
- source_probe_scan_receipt.json — 重い有限走査の個別実行記録。
- verification.json — バージョン、出力、ファイルハッシュ。

残る目標は、必要な排除証拠の **index の大きさ**を制御すること、または大きい素数拡張の新根に対して衝突・重複・予算超過を一様に強制することである。今回の因子個数上界だけでは、その目標には届いていない。

## 参考文献

1. S. W. Graham, [Unitary Perfect Numbers with Squarefree Odd Part](https://www.fq.math.ca/Scanned/27-4/graham.pdf), Fibonacci Quarterly 27 (1989), 317–322.
2. Jennifer DeBoer, [Non-Existence of Certain Unitary Perfect Numbers](https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf), Pi Mu Epsilon Journal 9(9), Fall 1993, 601–606.
3. Mason Hargrave, [Unitary perfect numbers with nearly squarefree odd part: Lean-verified results (Erdős Problem 1052)](https://doi.org/10.5281/zenodo.24734755), paper v2 / bundle v6, 2026-12-02公開の記録。PDFの日付は12月1日。
4. Andrew V. Sutherland, [MIT 18.785 Lecture 18](https://math.mit.edu/classes/18.785/2018fa/LectureNotes18.pdf), Theorem 18.1.
5. [前回の文献監査（Hargrave / DeBoer を含む）](https://github.com/miracleyacchi-lab/open-math-research/blob/d87e1187097a153709a16f6dd93aa105eaed7b2c/Erdos1052/Reports/source-path-dyadic-valuation-20261206/LITERATURE_AUDIT.md)。
6. [古典文献、2025年論文、2026年 preprint を含む累積監査](https://github.com/miracleyacchi-lab/open-math-research/blob/5dae4e70c4ff0c6331cb6eec7156e09d9b58551f/Erdos1052/Reports/boolean-cut-cancellation-20261206/LITERATURE_AUDIT.md)。
7. [現在の一般問題の定義](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean)。2026-12-06確認、一般有限性は research open。
