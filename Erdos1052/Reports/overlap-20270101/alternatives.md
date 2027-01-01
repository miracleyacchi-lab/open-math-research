# 絶対上界と無限性の量化

$\mathcal U=\{n\ge1:\sigma^*(n)=2n\}$、$K(n)=\Omega(n)-2\omega(n)+3$ とする。

[公開稿の Unitary.md と Unitary.lean](https://gist.github.com/lania980/9a48976afd8a1b3933863102d2422960) の有界欠損有限性定理を使う。同稿の $\Omega-2\omega$ の上限を $B-3$ とすれば、各整数 B で $\mathcal U_B=\{n\in\mathcal U:K(n)\le B\}$ は有限。このノートでは公開された定理を引用し、Lean の再コンパイルは行っていない。

全解に共通な上限 B があれば $\mathcal U=\mathcal U_B$ なので有限。逆に有限なら K の値域も有限で上に有界。従って無限性は「任意の B に対し $K(n)>B$ の解がある」と同値。さらに無限なら $\mathcal U\setminus\mathcal U_B$ は各 B で無限であり、相異なる任意の解列で $K(n_j)\to+\infty$。

これは二つの結論の両立不能性を示す。どちらが真かの決定は残る。有限範囲の探索で最大値が得られても全域上界にはならず、解に依存する上界の右辺が発散し得ることも解の無限性を意味しない。