# Erdős 1052 H2 — irrational prime-chain products and an effective conditional uniform bound

2026-11-30 (JST). Research-only. The original H2 remains open. This is a global result under two extra structural bounds; it does not restrict exponents to a finite search range. No Lean kernel acceptance is claimed.

## 1. Exact setting and theorem

Let a,e>=1 and P be a finite set of distinct odd primes other than 5. Assume the unchanged balance

    (2^a+1)(5^e+1) product_{p in P}(p+1) = 2^(a+1) 5^e product_{p in P}p.     (E)

Put F(P)=product_{p in P}(1+1/p), R(a,e)=2^a/(2^a+1) * 2*5^e/(5^e+1). Thus F(P)=R(a,e).

An ascending chain is a sequence of distinct primes p_0<...<p_l in P such that p_i divides p_(i+1)+1. Let L(P) be the maximum number of vertices in such a chain, with L(empty)=0. Write

    K(P)=|P|-L(P),
    M(P)=#{p in P: 5 divides p+1}.

**Theorem A (effective conditional uniform bound).** For every pair of nonnegative integers K,M there exists a computable integer A(K,M) such that every balance (E) with K(P)<=K and M(P)<=M has a<=A(K,M). This is uniform in e (including unbounded e), prime sizes, and chain length. The statement also holds with any fixed additional lower bound e>=e_min>=1.

In particular, for bounded e the second condition follows from the exact valuation ledger M(P)<=sum_{p in P}v_5(p+1)=e-v_5(2^a+1)<=e. Therefore if there were actual solutions with e fixed and a tending to infinity, then |P|-L(P) must tend to infinity. Long chains alone, even with a fixed number of extra vertices, cannot provide an unbounded-a family.

Theorem A does NOT assert a uniform K or M for all official H2 candidates. It does not solve H2.

## 2. Irrationality lemma for an infinite dyadic prime chain

**Lemma.** Let p_0<p_1<... be odd primes satisfying

    p_i+1 = 2^h_i p_(i-1)   (i>=1, h_i>=1).

Then the convergent product product_{i>=0}(1+1/p_i) is irrational.

**Proof.** Set H_0=0, H_i=h_1+...+h_i. The recurrence and its telescoping product give

    p_i/2^H_i = p_0 - sum_{j=1}^i 2^(-H_j),
    product_{j=0}^i (1+1/p_j) = (p_0+1)*2^H_i/p_i.

Put x=sum_{j>=1}2^(-H_j). The series converges, 0<x<=1, and the limiting product is (p_0+1)/(p_0-x). If the latter is rational, then x is rational. The binary digits of x given by ones at exactly the positions H_j are eventually periodic. This is the usual finite-remainder argument for rational binary expansions; if x is dyadic the nonterminating representation is eventually all ones, which is also periodic. There are infinitely many ones, so a period of length D contains m>=1 ones and the gaps h_j eventually repeat with period m.

For a fixed index j sufficiently far along that periodic tail, composing the same m successive affine recurrences gives, for all k>=0,

    p_(j+(k+1)m) = 2^D p_(j+km) - c,

for a fixed integer c. Modulo the odd prime p_j, the affine map x -> 2^D x-c is a permutation of the finite field. The orbit starting at zero therefore returns to zero after a positive number k of steps. Hence p_j divides p_(j+km), which is a strictly larger prime. Contradiction. This also proves that no eventually periodic exponent-gap sequence can support an infinite chain of distinct primes. QED.

The lemma applies to any chain which has this recurrence after discarding finitely many vertices; multiplying its product by the rational product of the discarded primes cannot change irrationality.

## 3. Uniform bound on the contribution beyond a cutoff

For a finite P satisfying (E), every ordinary odd prime q other than 5 occurs exactly once among the source factors and all successor factors if q is in P, and zero times otherwise. Thus p->q for ordinary q|p+1 is a descending graph with successor closure, no squared ordinary successor, and at most one parent per vertex. In particular, every ascending chain satisfies p_(i+1)-1>=2(p_i-1).

The following tail estimate does not require (E), only such a chain C with |P\\C|<=K. If B is an integer >K+2, then

    sum_{p in P, p>B} 1/p <= (K+2)/B = g_K(B).

Indeed each of the at most K off-chain primes contributes at most 1/B. The large vertices on the chain start at r>B and their reciprocal sum is bounded by the geometric series 2/(r-1)<=2/B. Since product(1+x_i)<=1/(1-sum x_i) for nonnegative x_i with sum<1,

    F(P cap [3,B]) <= F(P) <= F(P cap [3,B])/(1-g_K(B)).                (T)

This estimate covers the entire unbounded tail and needs no prime number theorem, enumeration of smooth leaves, or assumption on how many primes occur.

## 4. Compactness and proof of the uniform bound

Suppose Theorem A is false for fixed K,M. Choose actual solutions (a_j,e_j,P_j) with a_j->infinity and a maximum chain C_j with |P_j\\C_j|<=K. Extract a subsequence with either e_j fixed at e_0>=1 or e_j->infinity. Let e_* denote e_0 or infinity and define 5^(-infinity)=0.

By diagonal subsequence extraction, membership in both P_j and C_j stabilizes for every fixed ordinary odd prime. Write S and C for the limiting sets. Then C is contained in S, |S\\C|<=K, and at most M primes in S have 5|p+1. All ordinary successor closure, multiplicity-one and unique-parent conditions pass to S because they concern only finitely many fixed prime memberships at a time. Consecutive vertices of C in increasing order have the chain relation: their membership and the absence of intermediate marked vertices stabilize on a finite initial interval.

By (T), or its reciprocal-sum version, F(P_j) converges to F(S): the log-products of fixed finite prefixes eventually agree, while the remaining log-products are bounded uniformly by g_K(B)->0. The same bound passes to S through finite truncations. Thus

    F(S) = lim R(a_j,e_j) = 2/(1+5^(-e_*)).                          (L)

The right side is rational.

If S is finite and e_* is finite, the RHS is 5^e_0 / ((5^e_0+1)/2), with odd numerator and odd denominator. A nonempty finite S has F(S) with even numerator and odd denominator, so equality is impossible. Empty S gives F=1, also impossible. If e_*=infinity, RHS=2. For nonempty finite S, its largest prime r remains in the denominator of F(S): no p+1 for p in S is divisible by r, since p+1<=r+1<2r and p+1 is even whereas r is odd. Hence F(S) cannot equal an integer; empty S again gives 1. In all cases S must be infinite.

Since S\\C has at most K vertices, C is infinite. List it p_0<p_1<... . For a chain vertex p_i, i>=1, its ordinary successor p_(i-1) occurs exactly once. Any further ordinary successor must be outside C: an earlier p_k in C, k<i-1, already has the unique parent p_(k+1). Each off-chain prime can be an extra successor of at most one chain vertex, so at most K chain vertices have extra ordinary successors. At most M vertices of S have a 5-factor in p+1. Past all those finitely many exceptions, the exact recurrence is p_i+1=2^h_i p_(i-1) with h_i>=1.

By Section 2 its tail product is irrational. The product of all other primes in S is finite and rational, so F(S) is irrational, contradicting (L). This proves existence of the uniform bound. No finite restriction on a or e or the chain lengths was imposed in this argument.

## 5. Effective finite-prefix certificate and proof of termination

Fix K,M,e_min>=1 (K,M may be zero). For B>K+2, let S be a candidate prefix of a hypothetical balance with a>=B. It suffices to enumerate subsets of the ordinary odd primes <=B satisfying closure, unique parents, no squared ordinary successor, K(S)<=K and M(S)<=M. These constraints are necessary for prefixes of actual solutions: all children of a small prime are smaller than that prime, and the intersection of a chain with the prefix is again a chain (possibly empty). Each such S is the disjoint union of the downward trees of its internal roots. There are at most K+1 roots, since at most one lies on a longest chain. Recursively enumerate admissible descendant closures for individual roots, then enumerate disjoint unions of at most K+1 closures. Its longest chain length is the maximum depth among the chosen root trees. Reject if K(S)>K or M(S)>M. This procedure is exhaustive even though no sources or exact exponent restrictions are imposed.

Write C_e=2*5^e/(5^e+1), g=(K+2)/B. By (T), every actual prefix has

    (1-g)*R(B,e) <= F(S) <= C_e.

Set cut=max(B,e_min). For e_min<=e<cut test the exact interval above individually. For every e>=cut, the single relaxed interval [(1-g)*R(B,cut),2] covers them all, by monotonicity in e. Check these inequalities with rational arithmetic only. If no prefix is feasible, no actual balance with e>=e_min,a>=B and the two structural bounds exists; a<=B-1 is proved. A feasible prefix is NOT a unitary-perfect witness.

The process B=2^j B_0 must eventually find a cutoff with no feasible prefix. Otherwise pick one feasible prefix at each unbounded cutoff B_j, and choose a compatible e_j (for a grouped e>=cut interval, take e_j=cut; the upper endpoint 2 may be slightly larger than C_e_j, but the discrepancy tends to zero). The lower and upper interval endpoints tend to the same rational limit along a subsequence with e_j fixed or tending to infinity. The prefix sets have the same closure, unique-parent and bounded off-chain and 5-bearing counts as used in Section 4. Apply its compactness/irrationality argument to these finite prefixes, rather than actual balances, using their interval squeeze instead of (E). This is a contradiction. Thus the search terminates and produces a computable A(K,M) (though it may be enormous).

## 6. Exact executed results

The standard-library program `erdos1052_single_ray_bound.py` implements the above exhaustive prefix test. It uses a smallest-prime-factor sieve, recursive disjoint descendant closures, exact fractions, and the longest-path depth of rooted trees. It never treats a feasible prefix as an actual solution. The regression checks the normalized identity for the known examples 60, 87360 and 146361946186458562560000; verifies closure and tail bounds on their finite prefixes; and checks affine return-to-zero modulo six odd primes for five repeated blocks. The actual output starts `EXACT_REGRESSION_ACCEPTED`.

For the H2 lower exponent constraint e>=41, the executed runs prove:

| K | M | Empty-prefix cutoff B | Conditional bound on a |
|---:|---:|---:|---:|
| 0 | 0 | 32 | 31 |
| 1 | 1 | 32 | 31 |
| 2 | 2 | 64 | 63 |
| 3 | 2 | 256 | 255 |

At K=4,M=2; K=4,M=4; K=5,M=2, the runs capped at B=512 still have feasible relaxed prefixes. These are not counterexamples. No numerical bound for these pairs was obtained in this run. The general termination theorem is mathematical, not an extrapolation from these numerical runs.

To reproduce:

    python -I -S erdos1052_single_ray_bound.py --self-test
    python -I -S erdos1052_single_ray_bound.py --K 3 --M 2 --min-e 41 --max-B 256

Use `--max-B 0` to let the mathematical search continue until a bound is found; resource requirements may be impractical.

## 7. Consequence for the earlier infinite-limit approach

For an unbounded-a family of actual solutions, use the earlier uniform tail for arbitrary collision-free forests to extract an infinite successor-closed limit S with rational product (L), without assuming K or M bounded. If S has only finitely many 5-bearing nodes and finitely many terminal leaves, every vertex belongs to one of the unique upward chains starting at these finitely many leaves. If only one infinite chain survives up to eventual merging, all but finitely many vertices lie on it, so Section 4 gives the irrationality contradiction. Thus such a limit must have at least two disjoint infinite ascending chains; if instead its terminal leaves are infinite and 5-bearing nodes finite, infinitely many are Mersenne primes. The three possibilities are therefore infinitely many 5-bearing nodes, infinitely many Mersenne leaves, or at least two disjoint infinite ascending rays. These are necessary alternatives, not constructions of actual H2 counterexamples.

## 8. Sources and limits

- Unchanged official H2: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
- Earlier uniform-tail/limit research: the prior research note `ERDOS1052_H2_INFINITE_LIMIT_AND_ESCAPING_PARENTS_20261129.md` and its cited fork PRs #26, #28, #39.
- Graham's original ascending-chain technique: S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, https://www.fq.math.ca/Scanned/27-5/graham.pdf. The irrationality lemma and effective conditional result above are deductions in this note, not claims attributed to that paper.

A uniform bound on a for all official H2 candidates still requires controlling the multiple-long-chain or unbounded-5-bearing cases. No upstream proof or reduction submission is made; no Lean kernel verification of the new theorem is claimed.
