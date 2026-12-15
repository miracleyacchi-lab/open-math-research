# Parent-class losses in the sorted five-charge cutoff
2026-12-15 JST. Exact all-size partial result for the single-five odd-a H2. No absolute bound on X or odd a, Lean certificate, or closure claim.

## Setting
Use the exact source forest of the previous reports (cf. projected-marked-carry-20261215, section 1). For n=2^a 5^e prod p, ordinary prime rows p+1=2^h 5^w prod(child labels), h>=1, w>=0. Five-source forest has root product (5^e+1)/2, total h=Y=floor(X log_2 5), total w=e-X, X>=1. The argument only needs these identities, not odd-a congruence filters, primality of synthetic controls, or any bounded parameter. Define K=#positive w, d=Y-K>=0 and sort the K marked vertices in nondecreasing w, ties arbitrary. Let S_j=sum_{i<=j}w_i. Use the truncated value F_j=2 prod(root values) when every unselected positive vertex is replaced by -1 together with its descendants; zero-weight vertices are evaluated if visible. F_j even, F_j-1 nonzero. For j<K, F_j=1 mod 5^(w_(j+1)).

The elementary bound |2^h 5^w prod x-1|<=3^h 5^w prod |x| for odd nonzero x gives |F_j|<=2*3^(d+j)*5^S_j. Since 2*3^t+1<5^(t+1), w_j<=S_(j-1)+d+j-1. Define T_j=S_j+d+j+5, delta_j=2T_(j-1)-T_j=T_(j-1)-w_j-1>=4 and epsilon_j=delta_j/T_(j-1) in (0,1). Then T_j<=2T_(j-1) and e<=T_K since X<=Y. The older bound e<2^Y remains available independently.

## 1. Parent-sensitive two-step inequality
For 1<=j<K, v=v_j, w=w_j, T=T_(j-1), t=d+j-1, so T=S_(j-1)+t+5. Use the actual immediate parent u of v, or a single virtual parent for all roots. Let D_j be the sum of already selected marks in proper descendants of v, G_j the sum in the subtree of u (whole forest if virtual), J_j=G_j-D_j. Thus 0<=J_j<=S_(j-1)<T. We prove

    delta_j+delta_(j+1) >= min(T/4,J_j/2).                    (A)

If v is hidden behind an unselected ancestor, F_j=F_(j-1), and w_(j+1)<=T-5. Hence delta_(j+1)=T+w-w_(j+1)>=w+5. If w<=T/2 then delta_j>=T/2-1>=T/4; otherwise delta_(j+1)>=T/2. In particular every hidden step j<K satisfies epsilon_j+epsilon_(j+1)>=1/8 (indeed >=1/4).

If v is visible, its reveal changes -1 to m5^w-1, with m=2^h_v times the truncated child product, an even nonzero integer. Cut u to -1 in the pre-reveal forest and call the resulting even source value beta (beta=0 for the virtual parent). Along the chain above u the expression is affine in the value at u because the forest has no repeated occurrences. At u the leading term is multiplied by 1-m5^w. Therefore exactly

    F_j=beta+(F_(j-1)-beta)(1-m5^w).
    c=(F_(j-1)-1)/5^w is odd and nonzero.
    (F_j-1)/5^w=L-mc5^w, L=c-m(1-beta) is odd and nonzero.

Here |c|<=3^(t+1)*5^(S_(j-1)-w). In the nonvirtual case define Hout as the visible height outside the cut subtree of u when computing beta, Hdesc as the visible proper descendant height of v when computing m. Then |1-beta|<=3^(Hout+1)*5^(S_(j-1)-G_j), |m|<=3^(Hdesc+h_v)*5^D_j. The regions outside u and within v are disjoint, and together with v exclude at least the K-j unselected positives, so Hout+Hdesc+h_v<=Y-K+j=t+1. For the virtual parent take Hout=0 and S_(j-1)-G_j=0; beta=0 so the same estimate holds. Consequently

    |m(1-beta)|<=3^(t+2)*5^(S_(j-1)-J_j),
    |L|<=3^(t+3)*5^(S_(j-1)-min(w,J_j))
       <5^(T-2-min(w,J_j)).                               (B)

If w<=T/2 use delta_j>=T/4. If w<=T-J_j, use delta_j>=J_j-1>=J_j/2 for J_j>=2, and delta_j>=4 otherwise. In the remaining case min(w,J_j)>T-w, so (B) gives 0<|L|<5^w. Since mc5^w is divisible by 5^w, v5(F_j-1)=w+v5(L). The next cutoff congruence now implies

    w_(j+1) < w+T-2-min(w,J_j),
    delta_(j+1)>2+min(w,J_j).

Since w>T/2 and J_j<T, this proves (A). This covers all depths, all branching, all sorted ties, and both visible and hidden marks.

## 2. Global bound by number of parent classes
Group positive marks by immediate parent (roots share the virtual parent). Let g be the number of nonempty groups. For each repeated group event j<K let i<j be the immediately previous mark of that group in sorted order. Such marks are siblings, so w_i<=J_j. Let n be the count of these events (n>=max(0,K-g-1)).
If epsilon_i>=1/4, the following inequality is immediate. Otherwise w_i=T_(i-1)(1-epsilon_i)-1>=T_(i-1)/2, using T_(i-1)>=5. By (A), delta_j+delta_(j+1)>=T_(i-1)/4. Since T_(j-1)<=T_j<=2^(j-i+1) T_(i-1),

    epsilon_i+epsilon_j+epsilon_(j+1) >= 2^(-(j-i+3)).

Each index is counted at most three times: once as predecessor, once as repeated event, once as successor. The sum of j-i telescopes within each group, so sum(j-i)<=gK. Jensen's inequality for convex 2^(-x) gives, for n>0,

    sum_{k=1}^K epsilon_k >= (n/24)*2^(-gK/n).
    T_K=(d+5)*2^K prod_{k=1}^K(1-epsilon_k/2)
       <=(d+5)*2^K exp(-n*2^(-gK/n)/48).
    e <= (Y-K+5)*2^K exp(-n*2^(-gK/n)/48).                (C)

For n=0 use exponential factor 1; this also handles K=0. Can replace n by max(0,K-g-1) (monotonicity of n2^(-gK/n)). For bounded g and K tending to infinity the asymptotic exponential rate per positive mark is at most 2 exp(-2^(-g)/48), strictly less than 2. This applies even to unbounded marked width and arbitrarily large sibling classes. It is not claimed to dominate every prior bound pointwise.

## 3. Near-extremal consequences
Suppose e>=c0*2^Y for fixed 0<c0<1. Since e<=T_K, necessarily c0<=(d+5)2^(-d) and thus d=O_c0(1). Also sum epsilon<=2 ln((d+5)2^(-d)/c0)<=2 ln(5/c0).
Hidden events j<K each have adjacent loss at least 1/8, with each index counted at most twice, so there are at most 16 sum epsilon+1 hidden marks including a possible last one.
From (C), n2^(-gK/n)<=48 ln(5/c0). As Y tends to infinity, g>=log_2 Y-O_c0(1): if g>=2 log_2 Y this is immediate; otherwise n>=Y-O_c0(log Y)>=Y/2, and gK/n=g+O_c0(log^2(Y)/Y). Hence g>=log_2 Y-log_2(96 ln(5/c0))-o(1).

The number of true roots is bounded in terms of c0 alone. Each positive root with D_j>0 owns an earlier marked descendant that was hidden at its selection (because the root was then still unselected). These root subtrees are disjoint, so their count is at most the hidden-mark count. For positive roots with D_j=0 and d+6<=j<K, J_j=S_(j-1)>=j-1 and T<=3S_(j-1). Thus (A) yields delta_j+delta_(j+1)>=T/6 and epsilon_j+epsilon_(j+1)>=1/12. Such roots number at most 24 sum epsilon, plus at most d+5 early marks and one possible last mark. Zero-charge roots are at most d. In total the number of roots is <=2d+7+40 sum epsilon, in particular O_c0(1).

These constraints eliminate fixed-parent-class near-maximal escape families, with or without bounded marked width. They do not show that all hypothetical sequences with X tending to infinity are near-extremal, nor exclude g tending to infinity (even g~log Y), nor yield a uniform absolute bound on e, X or a. The remaining arithmetic bridge must use additional source identities or prime constraints. The bounds are proved independently of finite computations.

## Sources / scope
Prior source identity and marked-width bound: https://github.com/miracleyacchi-lab/open-math-research/tree/b9173bc4126155df97d209e7a6ab4d565941b3e7/Erdos1052/Reports/projected-marked-carry-20261215
Current theorem uses sorted signed truncation with an affine cancellation at the immediate parent, rather than the projected support carry inequality.
