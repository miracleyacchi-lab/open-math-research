# Erdős 1052 — rootward modular cuts for both exact sources

2026-12-03 JST. M = elementary paper proof; C = executed exact checks; P = uncompiled Lean candidate; O = open. The original H2 uniform absolute bound on a is **not proved**. This report gives a necessary inequality for every actual H2 solution, including the previously unanchored binary source when v5(2^a+1)=0. It gives a finite valuation-recovery algorithm for fixed topology and fixed opposite-base valuations; it does not give a uniform bound on topology or J=L+S.

Provenance: no GitHub communication this run, in accordance with the latest research workflow. The local explicit_run_cap_20261203, switch_rank_20261203, charged_core_20261202, packet_limit_20261202, and terminal_tail_20261202 reports were consulted. Historical exact H2 blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 remain the target; current shared ledger and novelty against concurrent work are not verified. Prior anchored valuation-merging theorem applies when a source has a fixed cofactor C>1; its C=1 restriction is genuine. Here we instead truncate vertex multipliers and use the obligatory ordinary prime 3 to avoid the zero difference even for the binary source with C=1. No claim of literature-wide originality. No external Diophantine theorem needed. The original problem is listed open at https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052 .

## 1. Exact setting

For an original H2 solution use n=2^a 5^e prod_P p, where P consists of distinct ordinary primes other than 2 and 5. The equality is

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p.

At each ordinary prime the supply is exactly one. Thus the ordinary factors of the two sources generate disjoint complete finite forests D2,D5. Every ordinary vertex has

    p = m_p prod_(q child of p) q - 1,  m_p=2^h_p 5^t_p,
    h_p>=1, t_p>=0.

Roots are ordinary source factors. All ordinary factors of p+1 have multiplicity one and every vertex has at most one parent. Write w=v5(2^a+1), X=w+sum_D2 t, Y=sum_D5 h. Cancellation and the strict normalized ratios give

    sum_D2 h=a-Y, sum_D5 t=e-X,
    0<X<=e, Y=floor(X log2 5)<=a.

The source products are R2=(2^a+1)/5^w and R5=(5^e+1)/2, since v2(5^e+1)=1. These are exact identities, not just abundance-ratio inequalities. Let alpha=log2 5.

## 2. General rootward-cut lemma

For a chosen set U of vertices, evaluate a signed integer z_p recursively. Whenever p belongs to U, assign z_p=-1 and do not evaluate any of its descendants for that root. Otherwise assign

    z_p=m_p prod_(q child of p) z_q - 1.

Call the vertices actually evaluated by the latter rule visible, V. They are precisely those whose rootward path (including themselves) avoids U. A descendant of a cut vertex is hidden even if it has a small multiplier. Let Z be the product of the signed evaluations of all original roots; empty product 1. All evaluations are odd and nonzero, because m_p is positive even and every child evaluation is odd. For b=2 or 5, if b^H divides m_p at every cut vertex, induction from children gives z_p congruent p modulo b^H at every evaluated vertex: at a cut vertex p is already -1 modulo b^H; at an active vertex the product operation preserves congruence. Consequently Z is congruent to the original root product modulo b^H. A separate induction gives

    |Z| <= prod_(p in V)(1+m_p).                                  (1)

Indeed for nonzero integer child evaluations, |m_p prod z_q -1|<= (m_p+1)prod |z_q|; cut vertices have magnitude 1. This proof works with arbitrary signed child evaluations and any cut set, not just leaves. It does not require the signed evaluations themselves to be prime.

**Unit rigidity.** An active vertex with |z_p|=1 must have z_p=1, m_p=2 and child product=1. Proof: z_p=-1 would give m_p prod z_q=0, impossible. z_p=1 gives m_p prod z_q=2; the product is a nonzero odd integer and m_p is even positive, forcing the claim. Thus if |Z|=1, every visible multiplier equals 2: start at each root, where every absolute value must equal 1, and descend through active vertices. In particular a visible vertex with multiplier 4 makes |Z|>1.

## 3. New unconditional two-source cut bounds

Binary side: fix 3<=H<=a, and any U2 all of whose vertices have h_p>=H. Put Z2,V2 as above. Since 2^a+1 is 1 modulo 2^H, we obtain

    2^H | (5^w Z2-1).

The right side is NOT zero. If w>0, it is nonzero since 5^w Z2 is an integer multiple of 5. If w=0, a is odd or divisible by 4 (2^a+1 is divisible by 5 exactly when a=2 mod4). For odd a, 3 divides 2^a+1, hence 3 is a true binary root with m_3=4. For 4|a, the odd ordinary source root product is 2 mod3 and 3 is absent from it, so some root beta is 2 mod3. Its successor contains the ordinary prime 3; unique supply makes 3 a direct child. Also ord_beta(2) divides 2a but not a, so its two-part is 2^(v2(a)+1)>=8. Fermat's little theorem yields beta=1 mod4 and h_beta=1. In either case 3 and its rootward path have h<=2, and remain visible for H>=3. Its multiplier 4 contradicts |Z2|=1 by the unit rigidity lemma. Thus 5^w Z2-1 is nonzero even in the unanchored case w=0. It may be negative; the valuation and absolute value are of the nonzero integer, not a positivity assumption.

Therefore for EVERY actual H2 solution and every such cut,

    H <= v2(5^w Z2-1),
    2^H <= |5^w Z2-1| <= 1+5^w prod_(p in V2)(1+2^h_p 5^t_p).    (2)

Five side: fix 1<=T<=e and any U5 all of whose vertices have t_p>=T. Then 5^T divides 2Z5-1, an odd nonzero integer. Hence

    T <= v5(2Z5-1),
    5^T <= |2Z5-1| <= 1+2 prod_(p in V5)(1+2^h_p 5^t_p).          (3)

The two inequalities are new rootward cuts in the local record, with no added assumptions on a,e,X,leaf count, number of roots or depths. They are not absolute a or e caps. In (2), the assumption H>=3 is important for the 3 anchor; no claim for H=1,2 without an additional anchor.

In high-dyadic binary branch k=v2(a)>=2, the individual root beta just used satisfies 2^(k+1) | beta-1. Apply the cut rule only to its subtree at any 3<=H<=k+1. The child 3 remains visible, so z_beta-1 is nonzero. Then H<=v2(z_beta-1) and 2^H<=1+prod_visible_beta(1+m). This variant does not include the other binary roots at all. In particular it isolates a rootward subtree which must have large visible cost if k tends to infinity.

## 4. Quantitative consequences of the cuts

Define hidden vertices W_j = D_j minus V_j, with h(W),t(W) denoting sums and |V| the count. As 1+m<=2m for m>=2, and 1+C prod(1+m)<=2 C prod(1+m) for C>=1, (2) implies

    H + h(W2) + alpha*t(W2)
       <= a + |V2| + 1 + (alpha X-Y)
       < a + |V2| + 2.                                          (4)

Here the equalities for the total valuations, including the source contribution w, were used. Similarly (3) gives

    T + t(W5) + h(W5)/alpha
       <= e + (|V5|+2)/alpha + (Y/alpha-X)
       < e + (|V5|+2)/alpha.                                    (5)

These inequalities charge the entire hidden subtrees, not merely the vertices with the large valuation. In particular let Hmax be the largest binary h and r its multiplicity; let N2=|D2|. If Hmax>=3, truncate all those r vertices, so h(W2)>=r Hmax and |V2|<=N2-r. This yields

    (r+1)Hmax <= a + N2-r+1.                                    (6)

It also holds if Hmax<=2: Y>=2 since X>=1; a>=r Hmax+Y, and N2>=r. Empty D2 is excluded from the definition of Hmax. For the five side, largest positive t Tmax with multiplicity s and N5=|D5| gives

    (s+1)Tmax < e + (N5-s+2)/alpha.                              (7)

Thus a very large individual multiplier cannot be hidden in an arbitrarily small rootward budget. Neither inequality bounds the sum of all small multipliers.

A simple elementary upper estimate for a with variable h but given X and N2 follows without Matveev. Sort h values h_1<=...<=h_N and let A_j=sum_(i<=j)h_i, A_0=0. If h_j>=3, truncate every h>=h_j. Every visible vertex has h<h_j and hence belongs among the first j-1 vertices. From (2),

    h_j <= A_(j-1)+j+alpha X <= A_(j-1)+j+3X.

For h_j<=2 the last inequality holds as well. Therefore A_j<=2 A_(j-1)+j+3X, and induction yields

    A_N <= (3X+2)2^N-3X-N-2,
    a < (3X+2)2^N-N-2.                                         (8)

The bound includes N=0. It assumes no additional bound on h or source-prime size and covers w=0, unlike the earlier anchored C>1 argument in terminal_tail_20261202. It is not stronger than every previous bound (notably previous fixed-vertex Matveev bounds that do not fix X). Since N2 and X can both diverge, (8) is not a uniform H2 upper bound. No earlier result is counted again.

## 5. Exact finite valuation-recovery algorithm (fixed topology)

For a fixed finite binary rooted forest topology, fixed t-vector and w, enumerate which h are 1 or2 and their values; the remaining vertices are marked unknown with h>=3. If w=0 require a designated visible 3 with h=2,t=0, no children, and either a root or a direct child of a root with h=1. This is necessary for actual H2 by Section 3. It ensures the nonzero difference at all subsequent search states, even at trial assignments that later fail. At a state all unassigned h have a known lower bound lo>=3. Evaluate with all unknown vertices cut. If at least one unknown remains, compute k=v2(5^w Z-1). In every actual completion the smallest unknown h is an integer between lo and k. Enumerate that value and every nonempty subset of unknown vertices attaining it, assign the subset, and raise lo to that value+1. Each branch decreases the number of unknown vertices, and each state has finitely many successors because the integer difference is nonzero. At a terminal state evaluate the full tree and verify source equality (5^w R-1 is a positive power of 2), all primes, distinctness, closure, total h<=a, original filters and two-source compatibility. The algorithm is exhaustive under the specified fixed topology and opposite-valuation input; it needs no a cutoff. Invalid trial states need not be prime. For fixed five topology and h-vector, enumerate t=0 slots, then recover positive t using lo=1 and k=v5(2Z-1) by the same construction. The source constraint gives min unknown valuation <= a or e, by exact total budget, so the divisibility step always applies to actual completions. Empty sources are handled by the terminal check. This is different from merging signed monomial terms: it never expands a huge ancestor-ideal list, and handles the unanchored binary side. Neither topology nor the other-base valuation vector has been bounded across all H2 solutions.

## 6. Verification scope and remaining obstruction

Primary audit.py: small exact source factorizations by trial division yielded six ordinary-unique binary sources, three five sources (none is a new H2 solution). Four binary and one five nontrivial valuation-threshold checks. Seven inverse regressions on the known low-slot patterns recovered the actual high values without an exponent cutoff (73 visited states, 41 terminal states; numbers recorded in verification.json). 1,200 synthetic finite topologies with randomly chosen positive even smooth multipliers gave 2,400 congruence controls and 1,200 signed 3-anchor checks. These synthetic trees need not be prime or satisfy the source equation. In particular there is no small genuine high-dyadic H2 control; its anchor proof in Section 3 is universal, not a numerical inference.

Independent verify.py: uses a separate sieve, breadth/stack closure traversal, full multiaffine polynomial evaluation in vertex multipliers rather than the recursive signed-tree evaluation, independent bit-mask search for the seven inverse regressions. The source, threshold and inverse row counts agree. All 16 arbitrary-cut checks on the eligible small source thresholds, 12,288 polynomial congruences and 1,944 anchor checks from exhaustive four-vertex topologies and three multiplier choices, and 18 sorted-h inequality controls passed. These are arithmetic regressions, not proofs of the universal theorem by finite sampling. RUN.sh replays both JSON outputs and checks exact equality. No new kernel acceptance or axiom audit; Lean/lake absent. The candidate arithmetic lemmas in RootwardCutArithmetic.lean are uncompiled and do not formalize the whole H2.

O: The inequalities (2)-(5) give genuine constraints on every actual solution and an exact algorithm for fixed valuation inputs, but do not cap the number of visible low-valuation vertices or the number of leaves and switches. A divergent a-sequence with bounded h values but growing topology is not excluded. Neither bounded-X multi-ray limits nor X-divergent limits have been excluded in general. No new unconditional absolute a bound, no disjoint H2 class counted as closed. No official submission, assignment, lease, beat/note, or remote ledger update. Append-only local ledger/index entries are supplied. Next task must control the unbounded visible topology from the exact source equations, not enlarge the conditional bound (8).
