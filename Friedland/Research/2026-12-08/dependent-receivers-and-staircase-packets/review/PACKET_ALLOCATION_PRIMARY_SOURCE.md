# Packet 配分判定に対応する既知の一次出典

2026-12-08 確認。root が該当論文を発見し、literature agent も publisher PDF の定義 4 と命題 6（本文 p. 5）を直接確認した。関連語による広範な優先性調査は行っていない。

Ishan Arora, Srashti Dwivedi, Amitabha Tripathi, **Improved Two-Colour Rado Numbers for Linear Equations with Certain Coefficients**, *The Electronic Journal of Combinatorics* **32**(4) (2025), #P4.63. 公刊日 2025-12-12、accepted 2025-11-10、submitted 2024-11-19。

- DOI: https://doi.org/10.37236/13596
- Publisher PDF: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p63/pdf/

正整数の多重集合 a₁≤⋯≤aₙ と sᵢ=Σⱼ≤ᵢaⱼ に対して、同論文の **t-distributable** は、総和が Σaᵢ に等しい任意の t 個の非負整数需要を、元の entries の分割によって実現できることを意味する。重複 entries と空の bins を許す。命題 6 は必要十分条件を

\[
a_i\le\left\lceil\frac{s_i}{t}\right\rceil\quad(1\le i\le n)
\]

とする。整数条件を整理すると

\[
\sum_{j<i}a_j\ge(t-1)(a_i-1)
\]

と厳密に同値である。従って今回再導出された universal G-bin criterion は t=G とした既知定理そのものであり、独立した新規一般定理に数えない。

今回の研究で別に検討すべき部分は、cluster packets 1,…,k−1 の多重集合に対する条件の閉式化、balanced-cluster 条件との統合、及び actual graph-tag receiver へ配分結果を適用する論証である。この一次出典だけでは、それらの幾何学的構成又はその全 format の実現性までは証明されない。個別需要の配分が可能であることと、全ての需要への distributability も区別する。
