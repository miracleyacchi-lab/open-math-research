# Effective charge-skeleton branching inequality (2026-12-14 JST)

Status: elementary paper-level theorem (M), exact arithmetic regression (C), open H2 (O). The current official parent and both R1/R2 children were read live. The latest ledger (including the Astra Ultra second pass and weighted side-supply report) and the preceding five-source frontier-area proof were inspected. This is a targeted audit, not independent reproof of every archived result or exhaustive literature priority claim.

## Definitions and exact statement

Assume the exact single-five balance
(2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_(p in P)p,
where a,e>=1 and P consists of distinct ordinary primes outside 2,5. Ordinary primes have unique suppliers, hence form two ordinary forests F2 and F5. Write h_p=v2(p+1), w_p=v5(p+1), X=v5(2^a+1)+sum_F2 w_p, Y=sum_F5 h_p, W=sum_F5 w_p=e-X. Since v2(5^e+1)=1, cancellation gives 1<5^X/2^Y<2, i.e. Y=floor(X log2 5).

Let S be the ancestor-closed skeleton of vertices in F5 with a positive-w descendant (including the vertex itself). Put m=|S|, H_S=sum_S h_p and d(p)=number of strict ancestors in S. If W=0, S is empty. Otherwise m<=H_S<=Y. At each sibling group in S, including the virtual common parent of all roots, let m_j be the number of skeleton vertices in child subtree j, W_j its total five-charge. Define B=sum over all unordered sibling-subtree pairs min(m_i W_j,m_j W_i).

**Theorem.** Uniformly without bounds on a,e,L,K, any parity, including the 8|e sibling,
5^W <= 3 * 5^B * 2^[mY-H_S+m-sum_(p in S)d(p)h_p].
Consequently (W-B) log2 5 <= Y^2+log2 3. No prime-distribution hypothesis or analytic theorem is used.

## Proof

Process S first (permitted by ancestor closure), in depth-first order, sorting siblings by decreasing W_j/m_j. The other ordinary subtrees remain unprocessed. Let p_i be the selected vertex, R_i the current frontier product, D_i=R_i/p_i, H_i and W_i' the cumulative h,w before row i. R_0=(5^e+1)/2 and R_i+D_i=2^h_i 5^w_i R_(i+1).
The positive integral carry s_i=2^(1+H_i)R_i-5^(e-W_i') satisfies s_0=1, 5^w_i s_(i+1)=s_i+2^(1+H_i)D_i. Positivity follows inductively. It telescopes to
5^W s_m=prod_(i<m)(1+2^(1+H_i)D_i/s_i).
Because s_i>=1, H_i>=i, D_i>=1, and prod_(i>=0)(1+2^(-1-i))<exp(1)<3,
5^W < 3 * 2^(m+sum H_i) prod D_i (when m>0; W=0 trivial).

A complete ordinary subtree rooted at q has q<2^H(T)5^W(T) by local factorization and telescoping (the ratio is prod_(p in T)(1+1/p)>1). At each skeleton step, waiting frontier subtrees are disjoint, exclude the selected subtree, and contain exactly the later incomparable skeleton vertices. The outside-skeleton total h is at most Y-H_S in each step; its w is zero. The product of waiting roots is therefore bounded by 2^(Y-H_S+sum later incomparable h)5^(sum later incomparable w). On summing, the weighted w waiting cost equals B: incomparable vertices have a unique first divergent sibling pair, and sorting by W_j/m_j chooses the smaller of m_iW_j,m_jW_i simultaneously for every sibling pair. Denote the h waiting cost by C2. Thus prod D_i<=2^(m(Y-H_S)+C2)5^B.
Every unordered skeleton pair contributes its earlier h to sum H_i; an incomparable pair contributes its later h to C2 as well. For a comparable pair the missing h is that of the descendant. Therefore C2+sum H_i=(m-1)H_S-sum d(p)h_p. Substitute to prove the exact bound.

## Consequences

1. If B<=(1-delta)W for fixed delta>0, then e<=X+(Y^2+log2 3)/(delta log2 5)=O_delta(X^2). In every e/X^2 -> infinity sequence, B>=(1-o(1))W. This condition is necessary, not established for all solutions in the opposite direction.
2. If S is a single chain, B=0. All pure side branches are unrestricted in number and depth. The elementary result gives W=O(X^2). More sharply, the preceding report astra-ultra-second-pass-20261214/FIVE_FOREST_FRONTIER_AREA.md proves a fixed-window lemma: for fixed k,K, when H_i exceeds a threshold h_0(k,K), b_j=log2 D_j<=KY throughout a block of at most k rows, and log2 s_i<=(K+2)Y, the block charge times log2 5 is at most log2 s_i+sum b_j+Y. Here only S is processed, each D_i has pure side subtrees, so b_i<=Y-H_S<=Y. The recurrence gives s_i<=1+2^Y sum_(j<i)2^(1+H_j)<=2^(2Y+1), hence log2 s_i<=3Y for Y>=1. The at most h_0 early rows cost O_k(Y); partition the remainder into fixed k blocks, bound each overhead by 4Y, and let Y->infinity then k->infinity. Thus W log2 5<=sum_(i<m) b_i+o(Y^2)<=m(Y-H_S)+o(Y^2)<=Y^2/4+o(Y^2). Equivalently e<=(log2 5/4+o(1))X^2 along X->infinity (the X additive term is negligible). If m=o(Y) or Y-H_S=o(Y), e=o(X^2). This asymptotic refinement inherits the p-adic Subspace Theorem window lemma from the preceding report; it is not an effective threshold. No cap on the number of pure side subtrees.
3. If S has exactly two terminal tips and at the unique fork (possibly the virtual parent) one child skeleton is a singleton and the other has r vertices, then B=min(W_2,rW_1)<=r/(r+1)(W_1+W_2)<=r W/(r+1). Thus W <= (r+1)(Y^2+log2 3)/log2 5, and r+1<=m<=Y. This gives e=O(X^3), effectively, with arbitrary zero-charge side branches and no limit on r. If r is fixed the estimate is quadratic.
4. More generally the same elementary argument for any ancestor-closed nonempty subset S' of F5, with outside five-charge W_out, gives (W_in-B')log2 5 <= m'Y-H_S'+m'-sum d(p)h_p + m' W_out log2 5 + log2 3. For any root-to-vertex path pi, B'=0. Thus every e/X^2 -> infinity escape has W_out >= (1-o(1)) W/(|pi|+1), uniformly in the selected path. This explicitly forces off-path *five-charge*, not just a large ordinary side cofactor. It does not show that W is uniformly bounded.

## Arithmetic checks and scope

Local Python exact-integer regression executed: 6600 synthetic forest profiles (1..44 vertices, 150 each), with labels constructed bottom-up from arbitrary local h,w and child products; checked ordering cost B, depth identity and product bound. Also exact actual Wall fifth-number five-source chain 313->157->79, Y=6,W=1, s_final=3. Synthetic labels may be composite or repeated and are not candidate solutions. No official H2 or R1/R2 child solved. No Lean/kernel/axiom audit or official submission. The general uncontrolled regime B>=W, unbounded X, fixed-e binary-path escape and arbitrary leaf/exception counts remain. No universal absolute bound for a.
