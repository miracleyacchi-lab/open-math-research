# Erdős 1052 — 完全証明に向けた統合監査

2026-12-07 JST。**原問題と現在の H2 の完全証明は得られていない。** 本報告は、既存結果の適用範囲、今回確定した系、残る量化された命題を記録する。有限探索の完了や条件付き上界を、無条件の有限性証明として扱わない。

## 1. 今回確定したこと

過去の `global-followup` にある「41 の大域的排除」を再発見し、元の検証器と独立の実装で再検算した。これは以前からある定理であり、新発見としての優先権は主張しない。

その定理と小さい指数の直接検討から、次の系を全正整数 a,e に対して統合した。P を 2,5 以外の相異なる素数の有限集合とし、

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p \tag{E}
\]

が成り立つならば、

\[
\boxed{41\notin P,\qquad v_5(2^a+1)\le1,
\qquad a\not\equiv10\pmod{20}.}
\]

したがって、以前局所経路の調査に残していた

\[
a=2{,}173{,}610
\]

は、どの正整数 e に対しても完全な (E) へ延長できない。巨大な二進 source 全体の素因数分解は不要である。局所経路が成立することと、全体の積の等式が完成することは別の条件である。

証明・正確な有理数証明書・無限 tail の扱いは [GLOBAL_41_COROLLARY.md](GLOBAL_41_COROLLARY.md) にある。ここで制限したのは source 自身の指数 `v5(2^a+1)` であり、以下の全交差寄与 X ではない。

## 2. 原問題と、今回の H2 の定義

正整数 n の約数 d が unitary divisor であるとは `gcd(d,n/d)=1` をいう。

\[
\sigma^*(n)=\sum_{d\mid n,\ (d,n/d)=1}d
=\prod_{p^r\parallel n}(1+p^r)
\]

であり、unitary perfect とは `sigma*(n)=2n` を満たすことをいう。原問題 #1052 は、そのような n 全体が有限かどうかを問う。

現在追っている枝は

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`

であり、n の唯一の反復する奇素数が 5、`e=v5(n)>=41`、指定された剰余条件、`8∤e` などを仮定して、**全 n に先行する一個の定数 A** により `a=v2(n)<=A` を示す命題である。完全な定義を [TARGET_H2.txt](TARGET_H2.txt) に保存した。

特に `Odd e -> e % 6 = 1` は条件付きの含意であり、e が奇数であるとの仮定ではない。偶数 e も含まれる。`a=v2(n)` と `v2(a)` も区別する。

今回、上流 main の固定 commit `da357ed8b6655481d90960969bd376caa516496b` にある R3 を再取得した。全 source の blob は `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`。名前空間と import は旧保存版から変わっているが、`def H2` の本体は保存済み target と完全一致した（宣言外側の空白のみ除去して比較）。[UPSTREAM_R3_SOURCE.txt](UPSTREAM_R3_SOURCE.txt) は取得 source であり、本報告で実行した Lean 証明ではない。

上流の祖先還元は、この H2 に加えて他の仮説も必要とする。たとえば直近の R3 は `H1 -> H2 -> 親命題` であり、H1 は `8|e` の枝を担当する。さらに上には、反復する奇素数が 3 の場合、5 以外の場合、複数の場合などの分岐がある。この H2 の解決だけを原問題全体の解決と同一視できない。各 sibling の最新の採否をすべて確認したという主張もしない。

## 3. 完成に必要な二命題を、正確な量化で書く

(E) の素因数の重複禁止により、普通の素数は `2^a+1` から出る完全な閉包 D2 と `5^e+1` から出る完全な閉包 D5 に分かれる。辺 `p -> q` は `q|p+1`, `q!=2,5` を表す。

\[
X=v_5(2^a+1)+\sum_{p\in D2}v_5(p+1),
\qquad Y=\sum_{p\in D5}v_2(p+1)
\]

と定義する。閉包内の普通の素数を相殺すると、

\[
(2^a+1)F(D2)=2^{a-Y}5^X,
\qquad
(5^e+1)F(D5)=2^{Y+1}5^{e-X},
\]

\[
F(S):=\prod_{p\in S}(1+1/p).
\]

両方の F が 1 以上なので、

\[
2^Y<5^X<2^{Y+1},\qquad
Y=\lfloor X\log_2 5\rfloor,\qquad1\le X\le e.
\]

また `Y<=a` と `Y>=2X` から `2X<=a` である。

C(n) を H2 の結論以外の全仮定とする。次の二命題を区別する。

\[
\textbf{(U)}\quad
\exists K\in\mathbb N\ \forall n,\quad C(n)\Longrightarrow X(n)\le K.
\]

\[
\textbf{(B)}\quad
\forall K\in\mathbb N\ \exists A_K\in\mathbb N\ \forall n,\quad
C(n)\land X(n)\le K\Longrightarrow a(n)\le A_K.
\]

**H2 は (U) と (B) の両方が成立することと同値である。**

証明：(U) の K に (B) を適用すれば一個の A_K が得られる。逆に H2 の一様上界 A があれば、(B) では全 K に同じ A を使える。(U) は `2X<=a<=A` から従う。この同値性は必要な証明課題を分けるだけで、(U) または (B) の証明を与えるものではない。直接一様な a の上界を証明する方法も当然ある。

## 4. 有界 X について、何が閉じて何が残るか

既存結果は

\[
e\le 5^X\bigl(X+\lfloor\log_5(3X)\rfloor\bigr)
\]

を与える。従って X を固定すると e と五進側の閉包は有限の選択になる。しかし二進側の指数 a の上界は別途必要である。

既存の `charged-order-quadratic` では、正の五進寄与を持つ二進側の木の真正 source root p に対して

\[
B_* =\max\bigl(\{10\}\cup
\{\operatorname{ord}_p(2)/2\}\bigr),
\qquad a\,2^{v_2(a)}\le B_*^2
\]

が得られている。X の有界性はそのような木の個数を制限するが、root の位数 `B_*` を制限しない。ここに未証明の上界が残る。

今回の零寄与商定理を統合すると、固定した source `2^g+1` に全五進寄与が吸収されるクラスは閉じる。すなわち `a=gt`, t 奇数で、全寄与が固定 source の寄与 X_g に等しければ、

\[
W\left(\frac{2^{gt}+1}{2^g+1}\right)=0
\]

となり、可能な t は有限である。この結論は既存定理の直接の系である。

残るのは正の寄与 `X-X_g>=1` を持つ場合である。固定した charged vertex の真の source ancestor が増大する場合も、charged vertex 自体が増大する場合も排除できていない。「charged vertex のラベルが全部固定」という条件だけでは、寄与が全部固定 source に入ったとはいえない。

無限個の葉、複数の無限経路、包含関係のない support 列、成長速度の異なる経路も残る。一本の経路の積が無理数であることから、複数経路の積が有理数になることの不可能性は導けない。詳細、正確な条件、実際の整数による対照例は [completion_bounded_x.md](completion_bounded_x.md) に記載した。

## 5. 無界 X について、現在の収支条件では閉じない

二つの特別な素数 2,5 に関する収支行列は

\[
M=\begin{pmatrix}a-Y&X\\Y+1&e-X\end{pmatrix}.
\]

この場合、既存の hub minor 条件は上の `Y<X log2(5)<Y+1` という位相条件に還元され、独立した追加上界を与えない。詳しい式の変形は [completion_unbounded_x.md](completion_unbounded_x.md) にある。

同報告では、H2 の指数フィルター、source 自身の `v5<=1`、既知の二つの有限 source core の整除条件、指数収支を保ちながら X を増大させられる抽象的な数値 profile を確認した。**これは (E) の素数閉包を構成した例ではなく、H2 の反例でもない。** full source の普通素数の一意供給が欠けているので、そこを使う新しい議論が必要であることを示す論理監査である。

深さ・側枝積・桁の切替回数が増大するという必要条件も、それらの一様上界が別に証明されなければ矛盾にならない。今回、その上界は得られなかった。

## 6. 先行研究の確認範囲

今回の確認は、現行台帳、過去の読み込み済み一次資料・監査記録、以下の文献と定理の適用範囲を対象とする。世界中の全未公開研究やすべての付属証明書を再検証したとは主張しない。各担当の実際の読解範囲を source manifest に記録した。

| 文献・記録 | 確認した内容 | 原問題への限界 |
|---|---|---|
| M. V. Subbarao and L. J. Warren, *Unitary Perfect Numbers*, Canadian Mathematical Bulletin 9 (1966), 147–153, Theorems 3–4 | 固定した二進指数、または固定した素因数個数について有限 | その指数や個数の一様上界を与えない |
| S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322 | 奇数部分が squarefree なら 6,60,87360 のみ | `5^e`, e>=41 の反復を含む H2 は対象外 |
| Mason Hargrave, *Unitary perfect numbers with nearly squarefree odd part*, 取得済み v2、Zenodo record 24734755、2026-12-02 | 固定 w の五進側有限性、有限形状の評価、無限閉包の分析の範囲を原文と保存済み監査で確認 | w=X の有界性、一般の二進側有限性、複数無限経路を解決していない |
| Tom Maciejewski, *Bounded-box reductions in the Subbarao-Warren problem for unitary perfect numbers*, arXiv:2605.20475v2 | Abstract は有限探索範囲の結果であり有限性未証明と明記 | 本報告の一般上界の根拠には採用していない |
| 共有研究の source closure、stable core、charged order、quotient rigidity、weighted monomial、transition digit の各記録 | 必要仮定と結論の強さを相互比較 | 正の残余寄与、無界 X を閉じる定理は確認できない |

一次文献へのリンク：

- [Subbarao–Warren (1966)](https://doi.org/10.4153/CMB-1966-018-4)
- [Graham (1989), 原論文 PDF](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf)
- [Hargrave, 取得した v2 の record](https://doi.org/10.5281/zenodo.24734755)
- [Maciejewski, arXiv v2](https://arxiv.org/abs/2605.20475v2)
- [Formal Conjectures の原問題](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean)：今回取得した時点で `research open`。

Zenodo の最新 record への再接続は今回成功していないため、取得済み v2 より後の版が存在しないとは主張しない。上流の巨大な proofs/reductions 一覧も取得できなかったため、全 sibling の最新 status を読み終えたとの主張はしない。

## 7. 検証、成果物、残る結論

- [GLOBAL_41_COROLLARY.md](GLOBAL_41_COROLLARY.md)：全正指数での 41 排除と retained probe の扱い。
- [completion_gap_audit.md](completion_gap_audit.md)：祖先還元、量化、既存結果の適用範囲、再発見した定理の監査。
- [completion_bounded_x.md](completion_bounded_x.md)：有界 X の全体の不足。
- [completion_unbounded_x.md](completion_unbounded_x.md)：無界 X と二 source の収支監査。
- [completion_41_independent.py](completion_41_independent.py) と [出力](completion_41_independent.json)：27 頂点、7 成分、各成分の適格部分集合数の合計31という厳密な有限部分と解析的な無限 tail。
- bounded/unbounded 各検算、元の verifier 再実行結果、source manifests、正確な H2、検証状態を同じディレクトリに保存。

有限検算は PASS。これは一般命題の Lean 検証、上流での採用、原問題の解決を意味しない。今回、Lean の新しい実行はしていない。

**今回の確定成果は、旧定理の正しい統合、全 e での 41 排除の系、a=2,173,610 の完全解としての排除、および (U)/(B) の未証明部分の特定である。全 H2 に対する一様な a の上界はなお得られていないため、Erdős #1052 を解決したとは結論しない。**
