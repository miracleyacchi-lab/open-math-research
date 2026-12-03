# Erdős 1052 — critical residual prime support and multiple-ray limits

2026-12-03 JST. M = mathematical proof (using Evertse's stated theorem); C = exact finite verification; O = open. The original H2 unconditional exponent bound remains unproved. We establish a different criterion equivalent to boundedness of the actual H2 family, not the uniform bound required by that criterion.

## 0. Provenance

The start-of-turn shared-index request returned HTTP429 (haproxy queue timeout); no subsequent GitHub writes were attempted. Historical index and ledger blobs 9f2b67a992aa5ffe9f874c499fa78db58c0702fc and 712acf203d3d0911fb9752bed7880e770dab355e are not claimed current. Target H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623; pinned parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8, from the earlier verified record. The previous dominant-frontier and reverse-ray reports were read; all 11+8 local SHA256SUMS entries matched. Previous results are not counted again. No official submission, lease, assignment, beat or note change.

External input: J. H. Evertse, *On sums of S-units and linear recurrences*, Compositio Mathematica 53 (1984), 225–244, Theorem 1, equations (7),(8), printed p.227. https://www.numdam.org/item/CM_1984__53_2_225_0.pdf . Original PDF page images p.227,228 examined. We use the nondegenerate projective S-unit equation finiteness theorem over Q; no effectivity of its constants is assumed. Unlike the previous dominant-frontier theorem, no estimate involving ratios of boundary root sizes is needed. No literature-wide novelty claim.

## 1. Forests and residuals

An ordinary complete prime forest is a finite or infinite set of distinct primes other than 2,5; every ordinary prime factor of each p+1 occurs to exponent one, is included as a child, and has at most one parent. The integer m_p=(p+1)/prod(children) is 2^h 5^t with h>=1, t>=0. Its children are smaller than p. Sort its vertices increasingly p_1,p_2,... . Let R_n be the product of boundary roots of the first n vertices (no parent within that prefix), N_n=prod_(i<=n) m_(p_i). Then F_n=prod_(i<=n)(1+1/p_i)=N_n/R_n by exact cancellation. F_0=N_0=R_0=1. In an infinite forest F_n increases strictly to F_infty; the uniform tail bound below shows convergence.

Fix a rational measurement target T=A/B>1 in lowest terms. For F_n<T define r_n=A R_n-B N_n>0 and g_n=T/F_n-1=r_n/(B N_n)>0. The gaps g_n decrease strictly. In particular for any n>=1,

  g_(n-1)-g_n=(1+g_n)/p_n=(1+g_(n-1))/(p_n+1).       (1)

Mark only the following prefix indices, called critical indices:
* At a new leaf insertion at step j, mark j-1,j.
* At two consecutive unary steps j,j+1, if the sole child of p_(j+1) is NOT p_j, mark j-1,j,j+1. This is a switch between distinct upward paths.

These marks are determined by finite prefixes, may include the empty prefix, and are monotone under extension (additional vertices may newly mark a previous prefix). No leaf count, number of paths, depth, multiplier size, or frontier-size cap is part of the definition.

Write P_crit(T) for the union of prime divisors of r_n at all marked indices. For any fixed cutoff one can omit marks at the finitely many initial prefixes, without affecting the infinite-support conclusion. The principal result is:

**Theorem.** An infinite complete ordinary prime forest with rational product 1<F_infty<=T has infinitely many primes in P_crit(T). In particular the residuals at all prefixes cannot eventually be supported on any fixed finite prime set. Neither the individual residuals nor their exponents in S are assumed bounded in the proof. The measurement target need not equal the rational limit.

## 2. S-unit zero-sum partition lemma

For finite S containing the primes 2,5 and those dividing B, let Gamma be the multiplicative group of rational S-units, including signs. If infinitely many tuples of fixed length of nonzero signed elements of Gamma sum to zero, partition each tuple into minimal nonempty zero-sum blocks (successively remove a minimal zero subsum). There are only finitely many partitions. By Evertse's Theorem 1, in each minimal block the ratios of all entries belong to a finite set. Indeed (1,0,S)-admissible projective points with no proper zero subsum are finite. On a subsequence, the partition and its projective ratios can be fixed. In particular no block contains two entries whose absolute ratio tends to zero or infinity. If a set of entries is comparable in size along the subsequence and all others are negligible or asymptotically larger, that set must be a union of entire minimal blocks and its sum is identically zero on the subsequence. We call this exact scale cancellation. It is not the assertion that leading terms merely cancel asymptotically. We may pass to further subsequences for finitely many ratios. All applications below have at most eight terms and a fixed finite S. No variable-dimension or variable-S theorem is used.

## 3. Leaf insertions

Suppose all sufficiently late marked residuals have prime factors in some finite S; enlarge S by primes dividing B, and 2,5. Thus g_n at those marks belongs to Gamma. At a leaf p=m-1, equation (1) gives

  m g_(j-1) - m g_j - 1 - g_(j-1)=0.

There is one positive term, and all three negative terms are nonzero. No proper nonempty subsum is zero. Projective S-unit finiteness, with the constant term -1, gives only finitely many possible g_(j-1). Since g_n strictly decreases, only finitely many such leaf insertions can occur. This argument also works when the limit of g_n is positive. Consequently the number of branch insertions is finite: a leaf raises the number of boundary roots by 1, a unary step preserves it, and each branch consumes at least one more root than it creates. A forest with finitely many leaves can therefore be partitioned, after a finite prefix, into finitely many independent unary paths. Discard from the discussion paths with no further updates, leaving finitely many active infinite paths, each updated infinitely often.

## 4. Repeated unary updates across switches: exact identity

Let step j update one unary path, and step k>j update that path next, with no intervening update of the same path. Let p_j=q and p_k=m q-1 with m=2^h5^t. Put

  x=g_(j-1), y=g_j, z=g_(k-1), w=g_k.

By (1), (x-y)=(1+y)/q and (z-w)=(1+z)/(m q), hence

  m(z-w)(1+y)=(x-y)(1+z).                             (2)

If j is the last update before a switch away and k is the first update when returning to that path, j+1<k; all four residuals are at critical indices. In particular x>y>z>w>0, and all four gaps belong to Gamma if the critical residual support is finite. If there are at least two active infinite paths, there are infinitely many such pairs with j tending to infinity: the finite alphabet of active paths has infinitely many switches, and each active path appears infinitely often. Take two successive blocks of occurrences of a path, with their intervening blocks of other paths.

### 4a. Limit equal to the measurement target: the gaps tend to zero

We prove that no infinite sequence of S-unit solutions of (2) with x>y>z>w>0 and x->0 exists, for fixed S and m in Gamma positive. Put U=m z, V=m w. All eight signed terms in

  U-V-x+y+Uy-Vy-xz+yz=0                              (3)

are nonzero S-units. Also U>V>0 and U-V=(x-y)(1+z)/(1+y)<x-y. Use the fixed minimal-block partition and scale cancellation from Section 2.

Pass to a subsequence on which U/x has a limit in [0,infinity]. If U/x->infinity, the top-scale group contains only U,-V: V/U->1 by (2), and products with the small gaps are negligible. Exact cancellation would give U=V. If U/x->0, y/x->1, and the top group -x,y would give x=y. Both impossible. Hence we may assume U/x tends to a positive finite number. Also choose limits alpha=y/x and beta=V/U in [0,1]. The top group consists of U,-x and additionally y if alpha>0 and -V if beta>0. All four quadratic terms are negligible relative to x.

* alpha>0, beta>0: exact top cancellation gives U-V=x-y, contrary to z<y in (2).
* alpha=0, beta>0: top cancellation gives U-V=x, also impossible.
* alpha=beta=0: top cancellation gives U=x. Equation (3) becomes V(1+y)=y+x(y-z)+yz, so V/y->1. At scale y, the only remaining comparable terms are y,-V, because z<=y and x->0. Thus V=y exactly. Now U-V=x-y forces z=y, contradiction.
* alpha>0, beta=0: top cancellation gives U=x-y. Thus alpha<1, U/x has positive limit, and V(1+y)=U(y-z). Pass to a subsequence on which gamma=z/y tends to a limit in [0,1]. If gamma=0, V~Uy, while xz,yz,Vy are negligible relative to Uy. Scale cancellation gives V=Uy, contradicting V(1+y)=U(y-z)<Uy. If 0<gamma<1, the comparable terms Uy,-V,-xz,+yz must sum to zero, while -Vy is negligible. This forces V=U(y-z), again impossible. If gamma=1, V=o(Uy); the top remaining group Uy,-xz,+yz must cancel exactly, forcing U(y-z)=0. Impossible.

These cases exhaust the possible limiting ratios. Thus arbitrarily late repeated-update pairs with all four critical gaps in a fixed S-unit group cannot occur when g_n->0. The argument explicitly accommodates degenerate equations by partition into minimal zero subsums; it does not assert all eight terms form a nondegenerate tuple.

### 4b. Limit strictly below the measurement target: gaps tend to ell>0

Here x,y,z,w all tend to ell>0, each remains >ell, and x>y>z>w. If m is unbounded on these pairs, take m->infinity. The four terms involving m in (3) form an isolated top-scale group. Exact cancellation would give m(z-w)(1+y)=0, impossible. Otherwise pass to a fixed integer m (the multipliers are integers). The minimal zero block containing -m w must contain a positive entry. Its possible positive entries are m z, m y z, y, y z. The absolute ratios to m w respectively tend to

  1, ell, 1/m, ell/m.

Every one of the four ratios is STRICTLY greater than its limit, because z>w, y>w and y>ell. Since the ratios within a minimal block take finitely many possible values, on a subsequence a positive entry's ratio must equal its limiting value, contradiction. This excludes the separated updates also when ell>0. This is the reason one can use the fixed target T=2 even when the actual rational limit is less than 2.

## 5. Exhaustion of all rational-limit cases

By Section 3 finite S at the critical indices implies finitely many leaves and branching vertices. An infinite forest has at least one active infinite unary path. If there are at least two, Section 4a or 4b contradicts the infinitely many critical repeated-update pairs. If there is exactly one, its infinite product is irrational by the preceding reverse-ray theorem. For completeness the needed argument: write the increasing primes p_i with p_(i+1)=M_(i+1)p_i-1 and B_i=prod_(j=1)^i M_j. The product telescopes to (p_0+1)/(lim p_i/B_i). If that limit alpha is rational U/D, drop an initial prefix so every prime in the multiplier support occurs infinitely often, and call that support J. Let d be the J-free part of D. Eventually r_i=d(p_i-alpha B_i) is an integer with 0<r_i<=d and coprime to J, by the positive tail of the series sum 1/B_i and the increasing valuations of B_i. Then r_(i+1)+d=M_(i+1) r_i determines the predecessor uniquely by stripping the J-prime factors. The set of infinitely recurring states is finite and the predecessor is a permutation there; all other states occur only finitely many times. Multipliers are eventually periodic. Each period acts on p_i by an affine map with multiplier supported on J, invertible modulo a sufficiently late prime p_i. Repetition returns its residue to 0, forcing a larger prime divisible by p_i. Contradiction. Thus the one infinite path has irrational product. Multiplying by the finite product of the other vertices cannot produce a rational total. This proves the theorem of Section 1, for every rational limit at most T. No assertion of irrationality of arbitrary products of rays without the critical-support assumption is made.

## 6. Effective positive gaps using only cardinality of residual prime support

Fix rational T>1, rational 1<L<=T, integers s>=0 and optionally B0>=0. Consider finite complete ordinary prime forests with F<L such that the union of prime divisors of all marked residuals (or only those at prefixes with largest vertex>B0) has cardinality <=s. The primes themselves and their sizes are arbitrary and may vary between forests. There exists a computable rational delta(L,T,s,B0)>0 with L-F>=delta for every such forest.

Use the uniform tail from the preceding singleton/dominant-frontier reports. Partition the forest into upward paths starting at distinct leaves (choose one child of every nonleaf). Along a path p_next-1>=2(p-1), so the reciprocal sum above 2^m on a path is <=2/2^m. Leaves are 2^h5^t-1. There are at most (m+1)^2 leaves <=2^m; for a leaf w-1 with w>2^m its whole path contributes <=4/w. Summing over dyadic intervals 2^j<=w<2^(j+1) gives

  sum_(p>2^m) 1/p <= U(m)=[10(m+1)^2+16(m+1)+24]/2^m ->0.

This bound is uniform, even for infinitely many leaves. From any prefix with product f<L and gap g=L-f choose the least m>=1 with 2 L U(m)<g. In the finite search, generate only next vertices q<=2^m, increasing from the current maximum label. Generate q by any subset of current roots as children, a 2,5-smooth even multiplier, and exact primality. Enforce f<L and at most s distinct prime factors at every currently determined critical mark; a mark on an earlier prefix can be added when the next vertex is seen. A finite extension whose first new label exceeds 2^m has gap >g/2, because its additional product contributes at most L times the reciprocal tail. Thus it is covered by the pruned gap. Prime factorizations here can be found by exhaustive trial division, with no assumed oracle.

The tree is finitely branching. If infinite, König's lemma gives an infinite branch. Its increasing products tend to some L'<=L; if L'<L, the chosen label bounds 2^m eventually stay bounded, impossible. Thus L'=L. The union of prime factors over its critical residuals has at most s elements: any s+1 would already appear in a finite prefix. The theorem of Section 1 forbids rational limit L. Consequently the tree is finite, and half its minimum visited gap is a computable positive delta. This termination proof does not need effective constants in Evertse's theorem. No uniform runtime bound is asserted. The optional implemented examples have explicit resource caps, and any such stop is recorded OPEN, not a completed gap certificate.

## 7. An equivalent criterion for the original H2 upper bound

For an actual positive H2 solution n=2^a 5^e prod_(p in P)p, use its full ordinary forest P and the single measurement target T=2. Define

  C(n)=| union_(critical prefixes i) primeDiv(2 R_i-N_i) |.

At the empty prefix the residual is 1. Then

  original H2 exponent a is uniformly bounded over its solutions
  if and only if C(n) is uniformly bounded over those solutions.        (4)

The nontrivial direction follows constructively from Section 6. For fixed s, first compute delta_2=delta(2,2,s,0)>0. The exact balance yields F(P)=2/((1+2^-a)(1+5^-e)). Choose J>=1 with 6*2^-J<delta_2. If a,e>=J, 2-F(P)<=6*2^-J<delta_2, impossible. Thus a<J or e<J. For each positive e<J compute the gap for the rational target L_e=2/(1+5^-e)>1, keeping the measurement target fixed at 2, not changing it to L_e. All the actual forests satisfy F(P)<L_e and C(n)<=s. Since L_e-F(P)<2*2^-a, the minimum of these finitely many positive gaps gives a computable upper bound on a. Empty e-range is immediate. This works without any bound on X, e, leaf count, number of components, or individual prime sizes. A fixed exemption cutoff B0 is also allowed throughout.

Conversely, if a uniformly bounded, then X uniformly bounded because the exact transfer identity gives Y=floor(log_2 5^X)<=a. Fixed X implies e bounded (earlier fixed-X finiteness; directly, D5 has <=Y vertices; e->infinity with X fixed would give, after extracting a subsequence, a finite rational product with denominator coprime to 5 equal to 2^(Y+1)/5^X, impossible since X>=1). Thus only finitely many pairs (a,e) are possible. Each pair determines its ordinary support uniquely, by taking the recursive complete closure of the prime factors other than 2,5 of the two sources 2^a+1 and 5^e+1. For a genuine solution this process is finite and unique. Hence the actual solution family is finite and C(n) bounded. This proves (4).

In particular every divergent sequence of actual H2 solutions has C(n)->infinity: any subsequence with C(n)<=s would contradict the fixed-s cap. Only the leaf and switch indices are needed, not every prefix. This is a new necessary condition and an equivalent boundedness target, not a proof of its required uniform bound. In particular it is not legitimate to assume residuals are smooth because N is smooth: the difference 2R-N need not be smooth. The known unitary perfect number 87360 (outside H2, e=1) gives residuals 1,2,10,14 on prefixes of {3,7,13}; already residual 14 has prime 7. This example illustrates the obstruction, not an H2 counterexample.

## 8. Executed arithmetic verification

`audit.py` and independent `verify.py` check 181 genuine finite prime forests (one known UP control) and 180 explicitly relaxed integer-label models, 1964 vertices,736 leaves,1217 unary steps,568 unary returns including 261 separated returns,1902 marked indices counted per forest. All endpoint, factorization, telescoping and critical-index identities agree. 10626 exact rational strict-four-gap controls (9 U=x,40 U=x-y) and 1980 positive-limit ratio comparisons agree with independent integer arithmetic. These controls do not assume the general infinite S-unit conclusion or replace the paper proof.

`gap_search.py` computes 12 examples with measurement target T=2, no exempt prefixes, s in {0,1,2} and L in {5/4,4/3,3/2,2}. Eleven closed, one resource-open (s=2,L=5/4). Independent `verify_gaps.py` builds a complete prime sieve to 2097152 and independently uses a reverse index of ordinary parts of q+1, direct rational products and BFS. All 11 closed rows match every exact gap and node/edge count; the closed examples contain 804 multiroot states in total (375 at s=2,L=2 and 429 at s=2,L=3/2) but no accepted switch, so the separated-return identity is checked separately in the genuine/relaxed controls. No claim that these tiny cardinalities are representative of arbitrary H2. For L=2, s=0,1,2, certified delta values are 1/2, 1751/6871, 3539/24019 respectively; e>=41 implies a<=1,2,3 by exact comparison at the next a. These are optional conditional examples, not disjoint new H2 exclusions. Independent logs and replay are included. Lean/lake unavailable; no new kernel acceptance or axiom audit.

## 9. Remaining unconditional gap

We have removed all size/dominance/width/leaf/mixed-valuation restrictions from the rational-limit exclusion under finite critical residual support. The marked prime-support count criterion is equivalent to H2, and has an effective upper-bound algorithm for each fixed count. The actual uniform bound on that count is NOT proved. Neither the exact source equations nor uniqueness of prime supply currently yields it: residuals are differences between the boundary product and a smooth integer, so their prime support can acquire new primes. No claim of unconditional absolute a-bound, no claim that every rational product of finitely many prime rays is irrational without a hypothesis, and no invented proof-completion percentage. The next genuine target is a source-derived constraint on the critical residual prime factors, or an alternative contradiction for arbitrary such factors. Local proof, reproducible controls and pending append preserved; live ledger publication not confirmed.
