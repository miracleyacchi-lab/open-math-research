# 共通 ell を持つ tensor-product 行への一次文献の利用可否

2026-12-08 JST。今回の調査は、normal chart の
\(\ell_\alpha\otimes v_{\alpha j}\) という実際の行構造に直接使えるかを
判断する限定的な検索・原文比較である。世界中の関連文献を網羅した
という主張や、固定 ell 補題の世界的優先権の主張はしない。

## 1. Rado：使える箇所と残る構造条件

出典：
[R. Rado, A theorem on independence relations, The Quarterly Journal of
Mathematics 13 (1942), 83--89](https://doi.org/10.1093/qmath/os-13.1.83)。
出版社の原論文書誌を確認した。以下では今回用いる線形形と帰結を明示する。

有限個の線形部分空間 \(F_e\subseteq V\) からそれぞれ一つの代表を選び、
すべてを独立にできるための必要十分条件は
\[
\dim\sum_{e\in J}F_e\ge |J|\qquad(J\subseteq E).
\tag{R1}
\]
任意の体についての線形独立性の命題であり、
非可換 rank や一般行列の仮定を使わない。

この形は次の帰納でも確認できる。真の非空 subset \(J\) で等号があるなら、
その部分を帰納で選び、その span による quotient で残りを選ぶ。
すべての真の非空 subset が狭義不等号なら、最後の空間の非零ベクトルを
一つ選び、その一次元 span で割って残りに帰納を適用できる。

最大の総 rank は
\[
\max\operatorname{rank}(v_e)_e
=\min_{J\subseteq E}
\left(|E\setminus J|+\dim\sum_{e\in J}F_e\right).
\tag{R2}
\]
上界は直接従う。下界は共通の補助空間 \(Z\) を加えて
\(F_e\oplus Z\) に(R1)を適用し、\(V\) へ射影すれば得られる。

今回、各 root の空間 \(F_j=L\otimes U_j\) を \(q\) 回ずつ繰り返すと、
一般の \(q\) ベクトルを各 \(F_j\) から取る最大 rank は
\[
\min_{J\subseteq[p]}
\left(q(p-|J|)+\dim\sum_{j\in J}(L\otimes U_j)\right).
\]
\(\dim L=w,\ \dim U_j=u,\ \dim K=k\ge u\)、
\(\dim\sum_{j\in J}U_j=\min(k,u|J|)\)、\(q\le wu\) なら値は
\(\min(pq,wk)\)。

**適用上の条件**：Rado で選べる行は各 \(L\otimes U_j\) の任意の行である。
そのままでは第一因子を共通の指定 tuple
\(\ell_1,\ldots,\ell_q\) に固定できない。
今回の fixed-ell Grassmann dominance を証明した後で、最大 rank を
達成する product Grassmannian の非空開集合を引き戻す必要がある。
この順序なら(R2)は正しく使える。実際の原稿はこの段階も
full-spark な共通 quotient による初等的 Lemma 2 で証明しているため、
Rado を外部依存にする必要はない。

## 2. Friedland Theorem 6.3：一般 rank-one 基底は既知

出典：
[S. Friedland, On the generic and typical ranks of 3-tensors,
arXiv:0805.3777v5, §6, Theorem 6.3](https://arxiv.org/html/0805.3777v5)。
確認した版は2011年1月21日。

正確な範囲は
\[
m,n\ge2,\qquad
(m-1)(n-1)+1\le d\le mn-1.
\]
このとき一般の \(d\)-次元部分空間
\(R\subseteq\mathbb C^{m\times n}\) は rank-one 行列で張られる。

今回 \(m=w,\ n=u=w-1,\ d=q=wu-c,\ 1\le c\le u-1\) と置けば、
この既知範囲に入る。したがって「上帯の一般 plane が何らかの
rank-one 基底を持つ」こと自体は今回の新しい結論ではない。

**不足する量化**：同定理の rank-one factor は自由に選ばれる。
一方の factor を事前に固定した任意の full-spark tuple に一致させ、
それをすべての root で共有することは同定理の結論に書かれていない。
今回の span map
\[
E^q\dashrightarrow\operatorname{Gr}(q,L\otimes E)
\]
の支配性、しかもその必要十分条件 \(wu-q<u\) を微分で示す部分が、
今回実際に必要な追加の議論である。既知の一般基底定理だけで
この量化を省略しない。

## 3. Higher-order MDS：関連はあるが、そのままの適用は確認できない

出典：
[J. Brakensiek, S. Gopi, V. Makam, Generic Reed-Solomon Codes Achieve
List-decoding Capacity, arXiv:2206.05256v4](https://arxiv.org/html/2206.05256v4)。
確認した版は2024年8月28日。Theorem 1.16 と Corollary 1.15 を確認した。

Theorem 1.16 は、共通の一般 \(d\times n\) 行列 \(H\) の列部分集合
\(A_1,\ldots,A_\ell\subseteq[n]\)、\(|A_i|\le d\) に対して
\[
\dim\bigcap_{i=1}^{\ell}\operatorname{span}H_{A_i}
=\max_{P_1\sqcup\cdots\sqcup P_s=[\ell]}
\left(\sum_{\nu=1}^s\left|\bigcap_{i\in P_\nu}A_i\right|-(s-1)d\right)
\]
を与える。共通列を持つ部分空間の交わりを扱う正確な定理であり、
体の標数によらない。

Corollary 1.15 は一般 Reed–Solomon code がすべての次数で
higher-order MDS になることを述べる。ただし「Vandermonde で node が
相異なる」ことによる通常の full-spark 性だけと、higher-order MDS の
全交差条件は区別する。後者の主張では node の一般性が重要である。

**今回への判断**：この定理が直接与えるのは一つの generator matrix の
列 span 同士の交差次元である。root ごとに選ばれる
\(U_j\) と共通 \(\ell_\alpha\) が tensor product として現れる
\(\ell_\alpha\otimes v_{\alpha j}\) の rank formula を、
そのまま同定する対応は今回の限定調査では確認できなかった。
別途正確な同定を示す前に公式を代入してよいとはしない。
今回の初等的な fixed-ell lemma は通常の full-spark 性だけを使い、
このより強いコード理論の仮定を必要としない。

## 4. 採用した結論

今回の全 \(q\le w(w-1)\) への延長は、抽象行列の一般性を新たな仮定として
導入することなく、固定共通 ell の span map の支配性を明示的に証明し、
最大 rank の非空開集合を実際の許容行へ引き戻して成立する。

一般 rank-one 基底の存在と独立 transversal の選択には既知の一次文献がある。
しかし、その二つをただ並べるだけでは共通 ell の条件は満たされない。
continuation_normal/PROOF.md の Lemma 1 がその橋渡しを担い、
Lemma 2 は必要な rank の開条件を外部定理なしで具体的に示す。
独立レビューは FIXED_ELL_DOMINANCE_REVIEW.md に保存した。
