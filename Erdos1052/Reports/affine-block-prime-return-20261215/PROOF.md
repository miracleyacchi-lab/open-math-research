# Affine-block prime-return obstruction and direct source-exponent caps
2026-12-15 JST. All-size paper-level result. No Lean verification, official submission or unconditional solution. Extends the previous rational-spine period report: a pure dyadic unary block has a bound with NO non-Wieferich hypothesis, from the exact binary source equation and the block's own bottom prime. Also gives an absolute numerical a bound given the odd product of the off-spine roots and spine five-charge, even when all off-spine primes are arbitrary. Under a drift condition the bound is substantially better (linear in that product times its largest prime), and for a sole Fermat root and unbranched non-3 subtree it grows like 5^W, now on a rather than v2(a).

## 1. Exact setting

An actual single-five unitary perfect number is
n=2^a 5^e prod_{p in P}p, with P distinct odd primes outside 5, a,e>=1, and

    (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p.

Each ordinary p has exactly one supplier of multiplicity one. Edges p->q for ordinary q|(p+1) decrease strictly, so there are disjoint complete binary-source and five-source ordinary forests. For an ordinary row use p+1=2^h 5^w prod child labels, h>=1,w>=0. Let c=v5(2^a+1), X=c+sum_binary w, Y=sum_five h. Exact cancellation gives binary group abundance 5^X/2^Y and five group abundance 2^(Y+1)/5^X, both >1. Thus X>=1, Y=floor(log2(5^X))>=2. Binary dyadic mass is a-Y. For any complete subforest of ordinary primes, the product of its row multipliers equals its root product times its ordinary abundance; the latter is <2. The root product of the binary forest, times 5^c, is 2^a+1.

## 2. Exact affine context of a block

Take ANY complete unary pure-dyadic block in the binary forest, with bottom actual ordinary prime q0 and rows above it

    q_i=2^h_i q_(i-1)-1, i=1,...,m, h_i>=1,
    H_i=sum_(j<=i) h_j, H=H_m, Q=q_m.

A block may be any contiguous subpath of such rows (not necessarily maximal). If m=0, H=0 and the conclusion is trivial. The bottom q0 is NOT included in the block's multipliers. Ancestors above Q can branch arbitrarily, or have arbitrary charges. Their child labels off this path remain actual fixed integers. Each ancestor acts affinely as x -> m_j x -1, with m_j=2^h_j 5^w_j product of its side-child labels, even >=2. Composing them gives top root A Q-B, A positive, 0<=B<=A-1, with A=1,B=0 when there are no ancestors. Indeed at each step A'-B'=m_j(A-B)-1>=1; equality A-B=1 requires every multiplier m_j=2.

Let D0=5^c times the product of all other binary root labels, so

    2^a+1=D0(AQ-B).

Set u=v2(A), d=D0 A/2^u, E=a-H-u, C=(D0 B+1)/(D0 A).
The root context d is odd, and contains only 5-charge and labels of roots outside the block's tree and side children above the block. It is coprime to q0: all these primes already have a distinct supplier and are disjoint from this block and its base subtree. The exponent E>=Y>=2 since H and u are disjoint pieces of binary-row dyadic mass. Also 0<C<=1; equality requires D0=1 and B=A-1, hence all ancestor multipliers are 2 and d=1. The exact equation becomes

    Q/2^H = 2^E/d + C/2^H.                                (1)

On the other hand, composing the pure block gives

    Q/2^H = q0 - S_H,     S_H=sum_(i=1..m)2^(-H_i).       (2)

Each H_i is distinct and positive, H_m=H, so 0<S_H<=1-2^(-H). Define theta=q0-2^E/d. Then

    theta = S_H + C/2^H, 0<theta<=1.                     (3)

## 3. Prime-return theorem: no non-Wieferich assumption

Let J=ord_(d q0)(2), defined on the odd modulus d*q0>=3. We prove

    H < J <= d(q0-1).                                   (4)

If d>1 then C<1, theta is a rational in (0,1) with reduced denominator exactly d and numerator r=d q0-2^E odd. Thus floor(2^H theta)=2^H S_H; the first H binary digits of theta are precisely 1 at positions H_i and 0 elsewhere. There is no dyadic binary ambiguity. If H>=J, let V=(2^J-1)*theta. This is a positive odd integer since d|(2^J-1), gcd(d,q0)=1, and r odd. Because 2^J theta=V+theta with 0<theta<1, its first J digits represent V, whose last digit is 1. There must therefore be an actual prime label q_i at H_i=J. Formula (2) truncated at J gives

    q_i=2^J q0-V.

But d*q0 | (2^J-1), so q0|V, hence q0|q_i. All ascending labels are strictly increasing (q_next>=2q-1>q for q>=3), contradicting primality. This proves H<J. The order divides phi(d*q0)=phi(d)(q0-1)<=d(q0-1).

If d=1, (3) has integral theta, so theta=1, C=1 and S_H=1-2^(-H), i.e. all h_i=1. If H>=ord_q0(2), at the corresponding row q_i=2^J q0-(2^J-1) is divisible by q0, contradiction. In fact d=1 cannot occur for a NONEMPTY pure block in an actual single-five balance: theta=1 implies q0=2^E+1 prime with E>=2. Therefore E is a power of 2, even, so the next prime candidate q1=2^(E+1)+1 is divisible by 3 and >3. The order bound also holds for empty blocks. QED.

The crucial new step compared with rational-spine-period-obstruction is taking the modulus of the bottom prime itself, and affine context from the exact 2^a+1 equation. No bound on side-root size, no Wieferich exclusion, no restriction on h_i, and no bounded dyadic valuation t is needed for (4). The numerical right side is NOT a uniform absolute constant as d,q0 vary.

## 4. Arbitrary spine and a bound on every individual row

Choose any full path from a binary root to a leaf; index its primes bottom to top p_0,...,p_m, with p_-1=1 only a formal leaf marker. For row i let S_i be the product of its ordinary side-child labels, empty product 1, and write

    p_i=2^h_i 5^w_i S_i p_(i-1)-1.

Let R0 be the product of other binary roots, R=R0 prod_i S_i, k the number of distinct primes in R, Z=c+sum_i w_i, and D=5^Z R (odd). Off-spine roots are disjoint, their complete trees cover ALL ordinary binary rows not on this path. No bound on the complexity of those subtrees is imposed. All affine ancestor d for blocks on THIS path divide D. More precisely, for top row i of a block or single row,

    d_i=5^c R0 prod_(j>i)(5^w_j S_j).

In particular d_i depends only on the odd factors strictly ABOVE the block; no powers of 2 or labels below the block are included.

For a single row of exponent h=h_i (including the leaf), repeat (1) with H replaced by h, E=a-h-u>=Y. With M_i=5^w_i S_i p_(i-1) odd, we get

    M_i-2^E/d_i=(1+C)/2^h.

The left numerator d_i M_i-2^E is an odd positive integer, so

    2^h <= (1+C)d_i <= 2d_i <= 2D,
    h <= floor(log2(2D)).                               (5)

This row cap includes arbitrary branching, charges, and arbitrary individual heights. It is not asserted to bound the total number of pure rows.

## 5. Explicit all-a bound with only D (and optional marked-row count)

Mark the leaf and every spine row having w_i>0 or S_i>1. At most s=1+Z+k rows are marked; also s_actual<=1+floor(log_3 D), since each nonleaf marked row has a distinct factor 5^w_i S_i>=3 in D, with multiplicity accounted for. There are at most s_actual pure unary blocks interspersed after these marked rows, including possible empty blocks. Let

    F_D(x)= (2D^2 x) * 2^(2D^3 x),  x>=1,
    s=1+min(Z+k, floor(log_3 D)),
    P_D=F_D iterated s times starting at 1.

This is an explicit integer, no hidden finiteness condition; D=1 can formally be included (no actual D=1 for a nonempty complete spine of a single-five solution, since then (5) forces leaf h<=1 and p_0<=1). Starting from p_-1=1, each marked row has new prime <2 D^2 times the previous value by (5) and 5^w S_i<=D. The subsequent pure block starting at q0 then has H < d(q0-1) <= D q0 by (4), so its top prime <=2^(D q0) q0. The map F_D is increasing and dominates the marked row followed by its pure block; induction through at most s such groups gives p_m <= P_D.

Now use the exact whole binary root identity 2^a+1=5^c R0 p_m<=D P_D. It follows that

    2^a < D P_D,     a < log2(D P_D).                    (6)

This bounds a itself, not just t=v2(a). Given any fixed bound on D, (6) is uniform over all solutions meeting that bound (take the increasing F at the fixed bound and a uniform iteration count). It also gives a cap from bounded Z and bounded off-spine root labels: R is squarefree and hence bounded by the product of the primes up to that label bound. Crucially no non-Wieferich condition at all is needed, and no a priori bound on lengths of pure blocks, total vertices, or complexity off the spine. It is conditional on D being bounded; D in an unrestricted solution may grow.

There is a useful equivalent mass interpretation. If H_off,W_off are the total binary row charges off this path, the complete off-spine forest satisfies R F_off=2^H_off 5^W_off, with 1<=F_off<2. Since X=Z+W_off,

    2^(H_off) 5^X / 2 < D <= 2^(H_off) 5^X.             (6a)

In particular, for bounded X, bounding the single geometric off-spine height H_off is exactly equivalent (up to fixed constants) to bounding D. Thus (6) gives a finite effective cap on a in every bounded-X family with bounded off-spine height along at least one root-to-leaf path, however many internal exceptional unary rows are on that path. Any hypothetical sequence with bounded X and a tending to infinity must have unbounded off-spine height for EVERY possible choice of path (the minimum such height tends to infinity). This is an effective one-spine obstruction rather than an inference that such a path must exist. Moreover, D bounded implies 5^X<2D, so the previous five-frontier estimate e<5^X (erdos1052_five_frontier_20261215.zip, PROOF Section 2) also gives e<2D. Combined with (6), this gives effective finite enumeration of all solutions with bounded D: both source numbers are bounded, and their descending ordinary-prime supply closures uniquely determine every ordinary label, or reject the balance. No new solutions are found.

In a bounded-X family having at most L ordinary binary leaves for a fixed L, some ascending path cover with at most L disjoint paths always exists by selecting one child of each internal vertex. Extend a path having maximal dyadic mass to a root-to-leaf path. If all other cover paths had uniformly bounded mass then its off-spine mass would be bounded, contradicting divergence of a by (6). More quantitatively for ANY such cover with L>=2, its second-largest path mass is at least min_path H_off/(L-1), since extending the largest path leaves at most the sum on all other paths. Thus any bounded-X, bounded-leaf, unbounded-a regime must contain two diverging path masses. This does not handle multiple simultaneously escaping paths or unbounded X.


## 6. Sharper bound when drift exists: linear in D times side-prime cap

The self-prime theorem is useful without ANY drift assumption. A sharper optional estimate applies when every nonempty pure block's d>1 satisfies: for some prime l|d with b=v_l(d)>=1,

    v_l(2^L-1)=b,    L=ord_d(2).                        (7)

From (3), at every period boundary jL<=H the digit is 1 (the numerator r is odd), and the corresponding primes Q_j satisfy

    Q_(j+1)=2^L Q_j-(2^L-1)*theta.

The translation mod l is nonzero by (7), and 2^L=1 mod l. Thus l consecutive period endpoints contain one divisible by l. None can equal l (l is either 5, or a side/root label in d disjoint from the block). Hence

    H < (l-1)L.

For an ordinary side/root divisor l, every endpoint also avoids -1 mod l by unique supply, and the sharper H<(l-2)L holds. For l=5 we use the former bound as bottom q0 may supply 5 (all subsequent pure rows do not). This works upward even when the block's first row is followed by arbitrary charged or branching ancestors.

If d=5^b (b>=1), use l=5 and L=4*5^(b-1), v5(2^L-1)=b. If d has an ordinary prime factor and its largest prime l is ordinary >=7 non-Wieferich to base 2 (2^(l-1)!=1 mod l^2), then l is squarefree in d, ord_d(2) not divisible by l because orders of all smaller prime powers are not, and LTE gives v_l(2^L-1)=1. If the only ordinary factor is 3, use 5 when present (ord_d(2)=lcm(2,4*5^(b-1))=4*5^(b-1)), or 3 for d=3. In fact 3 works also for d=3*5^b, with v3(2^L-1)=1. Thus a sufficient condition on all d is that all off-spine root labels >=7 are non-Wieferich. This is OPTIONAL and is not assumed for (6).

Define B=max(5, prime factors of R), B=5 when R=1. Under (7) every pure block has H<(B-1)d (since L<=d). The d values of different nonempty pure blocks strictly decrease from bottom to top, by at least a factor 3: between two maximal pure blocks there is a marked nonleaf row whose odd multiplier >=3, removed from the upper suffix. Therefore sum over pure blocks of d <= (3/2)D. By (5), total marked-row height <=s log2(2D).

Off-spine telescope: if H_off,W_off are binary dyadic and five-charge sums off the chosen path, then 2^H_off 5^W_off=R*F_off<2R, including the empty forest. Also X=Z+W_off, Y< X log2 5. It follows that

    H_off+Y < 1+log2 D.

Adding the three height estimates yields

    a < (3/2)(B-1)D + s log2(2D) + 1 + log2 D.          (8)

This improves (6) where (7) is available and directly bounds a. For arbitrary d that fail (7), use the self-prime theorem (4) and (6), not (8). No untested claim about Wieferich primes.

## 7. Special consequence: sole Fermat binary root, one other unbranched subtree

Suppose t=v2(a)>=2 and the entire binary source contains exactly one ordinary root p, and no direct five factor; equivalently 2^a+1=p is prime. Thus a=2^t. The root p=2 mod3 (since a even); its row supplies ordinary 3 exactly once, with h_p=1. (p+1)/2=2^(a-1)+1 has 3-adic valuation 1+v3(a-1), so t must be odd; otherwise a=2^t=1 mod3 and ordinary 3 has multiplicity >=2. This LTE calculation is elementary from odd exponent factorization. The child 3 is a leaf. There is at least one other child, since (p+1)/2 cannot be 3*5^w (mod4).

Assume the root has exactly ONE other child and its complete subtree is unbranched; take the unique path through it to the leaf. Now R=3, c=0, Z=W is all binary five-charge X, because the off-spine 3 has charge zero. Below the root the suffix d=3*5^m with m the already counted ancestor charge. For every pure block use l=3 in (7), with

    L_m=ord_(3*5^m)(2)=2 if m=0, else 4*5^(m-1).

The pure-block height is strictly below L_m. The values m for maximal nonempty pure blocks are distinct since between them an internal charged row must intervene; sum_(m=0..W) L_m=5^W+1. Internal charged rows other than the root have distinct suffix charges m<=W-1 and by (5) h<=floor(log2(6*5^m))<=2+3m; hence their aggregate is <=2W+3W(W-1)/2. The terminal leaf h<=2+3W, the p-root h=1, and off-spine dyadic mass of 3 is 2. Add Y=floor(log2(5^W)) to get

    a <= A(W):=5^W+6+5W+3W(W-1)/2+floor(log2(5^W)).      (9)

This improves the earlier bound on t to an exponential-in-W bound on a itself in this particular global one-root geometry. No upper bound on chain length, nonmodal heights, or individual charged-row count other than budget is needed. Under official H2 the t>=2 values allowed by its literal filters are 20,24,>=33; since t must be odd in this sole-prime-root specialization, t>=33. At W=14, A(W)=6,103,516,006 (see independently checked exact output; arithmetic formula (9) authoritative), less than 2^33. Thus all such H2 profiles must have W>=15, or a branching/non-sole-root geometry. This does not eliminate W>=15 or arbitrary binary forests.

## 8. Status and sources

- Official exact H2 retrieved 2026-12-15: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 . Its four listed R1/R2 children remain open; target is absolute bound on a. No claim of solving it.
- Immediate predecessor: https://github.com/miracleyacchi-lab/open-math-research/blob/b4494c1901464fa072d1986427fc181d179c9664/Erdos1052/Reports/rational-spine-period-obstruction-20261215/PROOF.md . The new exact affine-source context and self-prime return in Sections 2-5 do not assume its drift condition; Section 6 reuses its prime-supply drift mechanism with an upward exponent allocation and exact source telescope.
- Earlier binary-only critical-count cap: https://github.com/miracleyacchi-lab/open-math-research/blob/76789258a981a0d7b2f37260b65c1f8e33ea4896/Erdos1052/Reports/fermat-extension-rigidity-20261215/PROOF.md . The present bound does NOT require a bound on critical count; it instead needs the one-spine odd product. No Matveev used.
- Foundational Subbarao-Warren (1966), https://doi.org/10.4153/CMB-1966-018-4 . Recent Maciejewski bounded-box preprint https://arxiv.org/html/2605.20475v2 retrieved; its p-1 3-Higgs divisor obstruction is different from our p+1 affine theorem and not assumed. No exhaustive priority audit.

Main remaining issue: find an absolute bound on D=5^Z R for at least one binary spine in every actual H2 solution, or eliminate the unbounded-D regime by a different argument. It is not known here that this condition is easier than the original. The explicit self-prime estimate and sharper drift estimate are conditional upper bounds on a, not an unconditional solution. No new actual UPN.

Verification: both deterministic executions of check.py produced byte-identical output. The controls include 151 rational digit profiles with 67,168 exact long-division bits, 35,637 affine-row positions and 2,243 period boundaries; 7 additional Wieferich-containing denominator profiles; 1,610 nonzero drift controls; 4,000 arbitrary affine ancestor contexts and 663 one-row rational profiles; all 4 binary spines, 9 row contexts and 4 pure blocks in three known actual single-five balances; and the special integer bound (9) for W=0,...,79. Synthetic control rows are not assumed prime or claimed to form actual UPNs. These are arithmetic regressions, not proof by testing.
