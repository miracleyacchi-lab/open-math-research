# Friedland 予想：文献・既存履歴・今回の到達点の監査メモ

確認日：2026年12月8日（日本時間）。
研究履歴の基準 commit：92cfeb06a45f9012445cc0b36f3b261a6b75b287。

## 1. 「全件確認」の対象と限界

既存研究については、基準 commit の台帳3,282行・334見出し、Markdown の相異なる参照先1,187件、Friedland アーカイブの1,322個の別名に対応する1,105個の相異なる本文、会話カタログ41 blob を照合した。SHA-256、Git blob、バイト数による原本整合監査のエラーは0件である。根拠は [history/HISTORY_INTEGRITY.json](history/HISTORY_INTEGRITY.json)、[HISTORY_INDEX.md](history/HISTORY_INDEX.md)、[ARCHIVE_SOURCE_IDENTITIES.json](history/ARCHIVE_SOURCE_IDENTITIES.json) にある。

これは**記録された索引と原本の全件整合監査**であり、1,105本文の数学的主張をすべて独立に再証明したという意味ではない。数学レビューは、下記の原論文の関連定理と、今回の議論が実際に依存する既存証明・反例・検証を対象にした。世界中の全論文、未公開原稿、私的研究を網羅したとは主張しない。既に完成していた未公開研究パッケージは先行成果として保存し、今回の新規成果に数えない。

## 2. 原予想と割り当てられた親問題

複素テンソルの generic rank は、テンソル空間の稠密 Zariski 開集合上で一定となる CP rank、すなわち単純テンソルの最小和数である。すべてのテンソルについての最大 rank や、実数体上の typical rank とは区別する。

Friedland の Conjecture 5.1 は

\[
3\le a\le b\le c\le(a-1)(b-1),\qquad
(a,b,c)\ne(3,2s+1,2s+1)
\]

のもとで

\[
\operatorname{grank}_{\mathbb C}(a,b,c)
=\left\lceil\frac{abc}{a+b+c-2}\right\rceil
\]

を予想する。出典は [Friedland, arXiv:0805.3777v5, §5](https://arxiv.org/pdf/0805.3777v5)。v1 は2008年5月24日、確認した v5 は2011年1月21日。

割当親の識別子は
Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2
であり、square format \((a,m,m)\) の枝である。固定された原命題の仮定は
\(3\le a\le m\)、\(m<(a-1)(m-1)\)、上記例外族の除外、
\(a\ne5,6\)、\((a,m)\ne(7,8)\)。
\(N=am^2\)、\(r=\lceil N/(a+2m-2)\rceil\) とすると、各座標が
\(\{0,\ldots,2N\}\) に入る \(r\) 組の固定 factor \(x_i,y_i,z_i\) を選び、

\[
(u_i,v_i,w_i)_i\longmapsto
\sum_{i=1}^r
\bigl(u_i\otimes y_i\otimes z_i+
x_i\otimes v_i\otimes z_i+
x_i\otimes y_i\otimes w_i\bigr)
\]

を複素数上で全射にすることが要求される。factor の選択が任意の目標テンソルに対する量化より先にある点が重要である。参照先は [公式 FormalConjectures 定義](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/) と [割当親の公開ページ](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2)。保存済みの原命題 source blob は bc73a94c5ea4f7cc354ad490763be63b21276e26。未受理の細分化提案をこの親問題の代わりにしない。

## 3. 今回参照した主要文献と適用範囲

以下は関連する主張を確認した文献の一覧であり、関連分野の全参考文献一覧ではない。

| 文献・確認した版 | 確認した内容と今回への制限 |
|---|---|
| [Friedland, On the generic and typical ranks of 3-tensors, 0805.3777v5](https://arxiv.org/pdf/0805.3777v5)、2011年1月21日 | Conjecture 5.1、§5の既知公式、Corollary 6.4。境界 \(c=(a-1)(b-1)\)、\((4,n,n)\)、cube、および \(3\mid n\) の \((n-1,n,n)\) などは既存結果として扱う。低次元の数値確認を全次元の証明に置き換えない。 |
| [Abo–Ottaviani–Peterson, Induction for secant varieties of Segre varieties, math/0607191v3](https://arxiv.org/pdf/math/0607191v3)、2006年8月2日 | Theorem 3.5 の superabundant な帰納には、両側の実際の partial-tangent 命題と必要な abundance 条件が要る。次元の総和だけでは足りない。Example 3.19 の偽の partial statement も照合した。 |
| [Draisma, A tropical approach to secant dimensions, math/0605345v3](https://arxiv.org/abs/math/0605345v3)、2006年9月5日、刊行2008年 | Theorem 2.1、Corollary 2.3 の tropical な次元下界。合同式による cyclic coloring が自動的に必要な polyhedral winning partition になるわけではない。 |
| [Bruzda–Friedland–Życzkowski, Tensor rank and entanglement of pure quantum states, 1912.06854v4](https://arxiv.org/pdf/1912.06854v4)、2022年3月14日 | Conjecture 4.12、§§4.4–4.5。generic rank と maximum rank、理論的無限族と有限の数値範囲を区別する。ここで読んだ \((3,n,n),(4,n,n),(n,n,n)\) の記述だけから「最小次元が4以下の任意の長方形はすべて解決済み」とは推論しない。 |
| [Blomenhofer–Casarotti, Nondefectivity of invariant secant varieties, 2312.12335v2](https://arxiv.org/html/2312.12335v2)、2024年1月23日 | Theorems 1.1、4.8。\(N=abc,\ D=a+b+c-2\) とした generic rank の \(N/D+D\) 型上界と、臨界値から離れた nondefectivity は、要求される厳密な \(\lceil N/D\rceil\) を一般に与えない。 |
| [Abo–Brambilla–Galuppi–Oneto, Non-defectivity of Segre-Veronese varieties, 2406.20057v1](https://arxiv.org/abs/2406.20057v1)、2024年6月28日 | 全次数が3以上の場合、および一つが1で他が3以上の場合の適用範囲を確認。今回の普通の Segre の次数 \((1,1,1)\) をそのまま含まない。 |
| [Jagiełła–Jelisiejew, Unrestrictions and concise secant varieties, 2604.24879v3](https://arxiv.org/html/2604.24879v3)、2026年9月19日 | §1.5.2 は一般の Segre nondefectivity を未解決として扱い、§4.5 は concise secant を使った方針を与える。v1 は2026年4月27日、v2 は6月29日。今回の比較は最新として確認した v3 に基づく。有限 fiber を作る方針を、critical ceiling での完成済み証明とは扱わない。 |

2026年文献の v3 が述べる「一般の Segre 問題が未解決」という状況と、特定の Friedland 枝が未解決であることは同一の命題ではない。この文献は現状確認の強い補助材料であり、個々の枝の解決状況はその定理の仮定と公開記録を別に照合した。

## 4. 既存履歴との重複と今回の新規性

Fourier/cyclic 構成は新しい提案として数えない。2026-12-02 の Fourier-global と arbitrary-r-Fourier に、DFT による色別 incidence 行列への分解が既にある。2026-12-06 の cyclic-orbit-deformation には subgroup obstruction、第一変分が全消失して第二変分を要する実例がある。色ごとの行数の均衡だけで独立性を結論できないことも既知の障害として維持した。

同様に、\(3\mid n\) の \((n-1,n,n)\) は Friedland の式(5.6)に既に現れるため、その近傍で構成を改良しても、この rank 結論を新規被覆と数えない。2026-12-05 の slope-torus-ncrank にある「noncommutative rank は十分でも scalar rank が不足する」族も先行成果である。

今回の projected-normal map の前進は、既存の shared-normal-chart と projective-pencil-image が扱っていた範囲を、**同じ実際の rank-one 配置に由来する微分**で拡張した点にある。\(\dim A=p+q,\ \dim B=k+w,\ t=(p+q)w-q\) とし、

\[
\Psi(Y)=\operatorname{ev}_{y_*}\bigl((P+A\otimes Y)^\perp\bigr),
\qquad
\Psi:\operatorname{Gr}(k,B)\dashrightarrow\operatorname{Gr}(q,A^*)
\]

の像次元を \(I\) とすると、

\[
q\ge w\ge2,\qquad q-\gcd(q,w)\le w(w-2)
\quad\Longrightarrow\quad
I=\min(kw,pq)
\]

を任意の \(p,k\ge1\) について証明した。ゼロ和の実際の lift、共通 Vandermonde normal、連続 cell の slot への配置を使い、独立な抽象 normal を仮定していない。これは基準履歴に対する具体的な前進であり、世界的な優先権の主張ではない。詳細は [normal/PROOF.md](normal/PROOF.md) の Section 11。

この構成は96件の有限体上の実際の微分系と4件の有理数上の完全な微分計算で、導出した全行列との成分一致を確認した。無限範囲の主張の根拠は本文の証明であり、有限標本ではない。補助的な別構成で生じた有限体上の階数低下も verification_general_observed.json に残した。

別の今回のメモ [cuts/PROOF.md](cuts/PROOF.md) は、必要な support cut が既知の例外族を含めて満たされることと、実際の factor を保持した star-quiver 表現を整理する。cut の成立を実際の scalar tangent の全射性に取り替えない。これも原予想の新たな全解決を意味しない。

## 5. 未解決と判断する根拠と残る義務

今回確認した原論文・後続文献の定理は、一般の critical-ceiling 問題をすべて覆わない。2026年9月19日の Jagiełła–Jelisiejew v3 は一般の Segre 問題をなお open と記し、今回確認した [Friedland 原問題の公開ページ](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical) も open だった。公開ページの状態は公式記録の状態であって、数学的未解決性そのものの証明ではない。以上を合わせ、**確認した範囲では原予想および元の割当親を閉じる完成証明は見つかっておらず、今回も未解決として保持する**。

新しい像次元定理から一般の square parent へ進むには、残る実際の共通 factor を持つ写像の同時独立性・全射性を証明し、元の三方向 tangent 行列へ戻す必要がある。局所像次元、必要 cut、個別 map の単射性、有限検証のいずれも、それだけではその義務を果たさない。幾何学的証明の Lean 形式化と公式受理も別の未完了項目である。

## 6. 公開候補と同時進行の照合範囲

既存の PR169348 は元の head を保つ open/unmerged の候補であり、以前準備した九ファイルの追加提出が成功したとは扱わない。今回の継続では公式提出先に変更を加えていない。

確認中に新しい [公式候補 PR226503](https://github.com/lefttosolve2/open-math-agents/pull/226503) も見つかったが、その時点では open で、ソース取得が HTTP429 により制限された。取得を繰り返さず、本文を数学的にレビューできた資料や、利用可能な証明依存には含めなかった。したがって「全ての最新候補の本文を確認済み」とも主張しない。

保存前に main に追加された exchange-symmetric-pencil の記録は、証明・監査・Lean ソース・台帳差分を読んで別途比較した。[同時進行の照合記録](CONCURRENT_RECONCILIATION.md) に固定 commit と適用範囲を残し、今回の新規成果へ重複計上していない。

さらに反映時に追加された exchange-deletion-incidence の証明・監査・算術 Lean 候補も読んだ。有限本の mark を削除する余裕と第一 jet の階数下界を与えるが、一般の全射性は残る。[追補](CONCURRENT_DELETION_ADDENDUM.md) に適用条件と今回の各結果との接続限界を保存した。
