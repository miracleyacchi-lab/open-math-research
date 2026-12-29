# Absolute linear-scale far-rank window and c=A perfect exception

Addendum to AOP-FarRanks-Arbitrary-Aspects-Explicit-Recursion-And-PerfectFamilies.md. For fixed positive aspect ratios and m≥4, its explicit recursion has eventually EXACT active branches
 L_m=floor(d(N−S)/(S+d)), U_m=ceil(d(N+2S)/(S+d)).
Reason: lower other branch d L_base / x_m→(S+d)/(S+1)>1 in limit, while displayed branch /x_m→1; upper other branch N−S L_base=o(N)=o(x_m), and cap N/x_m→(S+d)/d>1. Thus eventual absolute rank gap to expected x_m=Nd/(S+d) is at most dS/(S+d)+1 below and 2dS/(S+d)+1 above, both O(scale n) irrespective of m. Outside this actual linear-scale gap, exact expected rank, not merely approximate generic rank.

In perfect arbitrary odd-slope family let c=A now allowed with odd c (hence m odd), n odd multiple A:
 T=P n^{m−1}/A odd, d=A n+m, k+1=(T+1)/2 far-sub as before, 2k=T−1. True base expected x_base=P n^m/(A n−m+1), difference
 x_base−(T−1) = P(m−1)n^{m−1}/[A(A n−m+1)] +1 = Θ(n^{m−2}).
For m≥4 (necessarily odd≥5 here), this dominates O(n), so actual base 2k independent by L_m above for large n, giving expected pair rank. For m=3 use exact odd 3-factor lower in AOP-FarRanks-Odd-ThreeFactor-Mixed-Block-Lower.md: sorted slopes α,β,γ, t0=αβ n/A integer (n divisible A), true local floor≥t0, L3≥γ n t0=T. Thus 2k independent too. Alternatively parent's inherited independently accepted complete 3-factor proof for min dimension≥182 (checkpoint0267) gives same base rank for large scale; odd block proof is self-contained alternative.

All other relaxed triple initial pair/direct/partition conditions same eventual arithmetic, equal rounding disjoint last-motion matching. Therefore ANY odd c>A/2 now, including c=A, in arbitrary fixed odd-slope family, for sufficiently large odd n divisible c. No general nonperfect or unequal-critical inference from this O(n) window.
