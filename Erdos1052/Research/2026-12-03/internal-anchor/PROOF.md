# Erdős 1052 — internal 3-supplier: uniform closure of ten structural classes

Target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` (unchanged). Research only. The original H2 is not proved. This extends the recovered anchor13 paper proof; neither the forest coverage argument nor the original statement is kernel-checked here.

## Hypotheses and inherited facts

Let a,e>0, e>=41, P a finite set of distinct ordinary primes other than 2,5, and assume the exact balance

    (2^a+1)(5^e+1) prod(p+1) = 2^(a+1) 5^e prod(p).

Use the original H2 parent restrictions. In this theorem e=2 mod 4. The recovered anchor13 report (Recovered/anchor13/README.md) shows a=2u with u odd and gcd(u,15)=1; 13 is a frozen root with sole child 7, F({7,13})=16/13; 3 is a leaf with exactly one ordinary supplier r, r is internal, r<=664, and r=2 mod 3. No bound on X is assumed. These inherited statements are M (paper proof), not new K. Replayed both prior anchor13 arithmetic programs; exact outputs matched. Since the five-source tree {13,7} consumes dyadic charge 1+3=4 and sum_P v2(p+1)=a, a>=4. The remaining residue condition then gives a>=14 (2,6,10 excluded).

## Uniform upper bound from an exact required-tree packing

For each r, all ordinary vertices other than r and 3 are 1 mod 3. If a candidate vertex p has repeated ordinary children, forbidden children, or intersecting descendant subtrees, it cannot occur. Construct all valid rooted trees with labels <=B by ascending prime labels, omitting 7,13 (frozen) and all other primes 2 mod 3. Factor p+1 exactly; if its ordinary children were valid and their subtrees are pairwise disjoint, they uniquely determine the full tree at p. Leaves are the labels p=2^h5^t-1 with h>=1,t>=0. This is exhaustive by induction on p, not a primality heuristic. If r itself fails this test, the class is impossible for *all* a,e: every child is smaller than its parent and no high label can repair a failed subtree.

Let F(S)=prod_{p in S}(p+1)/p. Any low prefix is downward closed. In the nonfrozen prefix there is exactly one tree containing r (and 3), and every other tree avoids 3. Distinct rooted trees have disjoint vertex sets iff their leaf sets are disjoint: any common vertex has a descendant leaf common to the two full trees. For the fixed r, set U=(B+2)/B and w(S)=F(S)U. For every available leaf subset L, let V(L) be the maximum product of w over pairwise disjoint trees avoiding 3 using leaves from L. With any b in L,

    V(empty)=1,
    V(L)=max(V(L-{b}), max_{b in m subset L} w_m V(L-m)),

where w_m is the largest tree weight among trees with leaf set m. The two alternatives exhaust whether b is unused or belongs to one packed tree. The maximum including the required r-tree is

    M_r=max_{tree S contains r} w(S) V(allLeaves-leaves(S)).

Thus the finite computation covers every possible low prefix, not merely a list of small source roots. Neither the number of high roots nor depth is restricted.

At every ordinary vertex choose its smallest ordinary child if any. The selected edges partition any forest into disjoint ascending paths from actual leaves. Successive labels q>=2p-1 imply the entire remaining path starting at p contributes at most (p+1)/(p-1), by comparing p_j>=1+2^j(p-1) and telescoping. Above B, a path either attaches to a nonfrozen low prefix root (at most one per root), contributing at most U, or starts at an actual smooth leaf p>B. Frozen 13 cannot extend upwards. The latter path factor is <=1/(1-2/(p+1)). Distinct high leaves correspond to distinct (h,t). For

    G_B=sum_{h>=1,t>=0,2^h5^t>B+1} (2^h5^t)^(-1),

we have prod(1-x_i)>=1-sum(x_i) for finite x_i in [0,1]; hence the product over all high leaf paths is <=1/(1-2G_B) when 2G_B<1. G_B is computed by exact geometric tails, including infinitely many pairs. Consequently

    F(P) <= C_r=(16/13) M_r/(1-2G_B).

Both programs enumerate all 61 prime candidates 7<=r<=664, r=2 mod3. They compute G_B in opposite orders and use independent factorization/packing implementations. B=16384 except B=65536 for r=149 (the smaller cutoff did not separate it). If C_r<T(A)=2/[(1+2^-A)(1+5^-41)], the exact balance and monotonicity force a<A. Results:

| r | a upper bound |
|---|---:|
| 113,227,569 | 4 |
| 443 | 5 |
| 479,599 | 7 |
| 239,383 | 8 |
| 149,191 | 9 |

All ten bounds contradict a>=14, closing those complete classes. The 46 other impossible subtrees fail exact downward closure. Only r in {11,23,29,47,59} remains in this e=2 mod4 class. All comparisons are exact rational, not numerical tolerances. The two complete JSON outputs match. The prior anchor13 restriction r<=664 is required and is not claimed newly kernel-proved.

## Limit and Lean

The remaining five classes have relaxed caps >2. This is *not* an existence proof of actual solutions, and increasing the cutoff alone is not a strategy for universal H2. The new result imposes no bound on X, number of leaves, or depth and covers both bounded and unbounded X in the closed classes. Odd e and e=4 mod8 are not addressed. For all remaining classes, a uniform a bound is still unknown; no progress percentage increased. The auxiliary Lean file proves the monotonic balance comparison and exact rational caps, not the subtree/packing/high-tail bridge or original H2. Formal candidate is activated for CI in the new research repository. Prior anchor13 and all archived sources remain archival unless independently ported and checked.

Reproduction: `python audit.py > verification.json; python verify.py > independent.json; cmp verification.json independent.json`. Both use only the Python standard library. Local Lean/Lake/Elan absent. Pinned research environment: Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Official checker, exact parent type, and one-file H2 proof still unavailable in the local environment. Do not substitute research CI for official acceptance.
