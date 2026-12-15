# The intermediate aspect interval for $27\le a<110$

Assume strict H3 and $c<L=a+b-2$. The established all-type $b\le3a$ band at $a\ge27$ extends, for $27\le a<110$, to
$$ b\le\max(4a,\lfloor a^2/4-6a\rfloor). $$
In particular this connects to an independent threshold starting at $a=110$; that threshold is not needed for the finite statement here.

The Node script requires the exported rescue checker. It enumerates $3a<b\le\max(4a,\lfloor a^2/4-6a\rfloor)$ and $b<c<L$, using the same largest $t$ and $d=E-g(t)$ as before. Remove equality and the wide positive gate as before. For $t\ge14$ apply G22 if $d\le\lfloor t^2/2\rfloor-2$, and for $t\ge21$ G23 if $d\le\min(t(t-7),\lfloor t^2/4\rfloor+(\lfloor t/2\rfloor+1)(L-4t)-2)$, from large-positive-offset-bands/PROOF.md at commit 50d1a60eb2bf178426f6d19233b3beb6de9ba7e1, blob 15cba8e0357ccf4842dd9602c9be6d6653efd671. This leaves 4,082 cases, all satisfying $d\le t(t-1)$. The previous rescue routine accepts 4,075. For the remaining seven, the script builds actual assignments by choosing the complement of the ordinary reservation by subset sums, and varying the number of bridges and preloads. The independent verifier checks the actual lists, so no optimum or completeness property of the search is assumed. One may use a different $t$ for the final assignment: only the local rank conditions are needed, not adjacency.

The verifier has exactly two geometric relaxations relative to the bounded-rescue proof:

1. An unpaired source may have any $e\ge D$ ordinary tests. For the single-rectangle gate take $D$ of them. For the G8 gate, the verifier still tests the loss bound on **all** $e$ tests; the dimension estimate is only improved by the extra $e-D$ equations.
2. At $(27,106,129)$ a clean bridge has weight $w=3$ rather than $1$. Each of the two endpoints is checked to be a small source, with exactly $D-w$ ordinary tests. Use the existing G16(ii) normalized test in all-small-positive-offsets/PROOF.md (blob 3705dee3c1521fbc6f5561b1a339b5919b975264): the special group of $w+1$ radials with the normalization and $w$ desired tests has loss at most $\max(0,w+2-h)$ at rank $h\ge2$. This is a local cost independent of the subsequent large-$t$ packing assumptions. The verifier explicitly checks the G8 loss at the actual maximum suffix width plus that penalty against $(A-h)(B-h)$, with rank one excluded as before by $r\ge L+1$. The whole bridge donor is disjoint from ordinary lists of its partners and the partners' groups are not used by one another. All $2w$ resulting ordered crosses are genuine tangent rows of the same shared star. The two normalized systems have full rank, which suffices by the normalized specialization of G16. On all other cases the previous unit penalty is unchanged.

The same intersection of opens, actual third-factor perturbations and grid argument apply without change. No negative-budget case was skipped; the script checks a zero count of $d>t(t-1)$ among the 4,082.


Combining the finite calculation and TRANSITION §1 of the base snapshot gives, for all a ≥ 27, strict H3 when c < L and b ≤ max(4a, floor(a²/4 − 6a)). For a ≥ 110 the quadratic bound is at least 4a, and the analytic result applies. For 27 ≤ a < 110 the finite calculation and the earlier LOW_C theorem cover the two intervals. There is no rank or budget assumption.
