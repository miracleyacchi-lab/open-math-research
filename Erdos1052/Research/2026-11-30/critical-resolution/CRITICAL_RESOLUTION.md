# Erdős 1052: critical-prefix resolution (2026-11-30)

Status: **research-only; original H2 open**. Target is
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.
Parent PR #42923 (merged) and shared ledger blob `361d7bd4e02c6d632c6428973ec2ef4d60b9335c` were read. This uses K25, K29/K30, K19/K20, and phase9 commit `378456cea23de1fc2c0374bb6c5925e84e9a35de` (66 files, 293 distinct audited declarations). Nothing is added to that checked count. No official submission or lease action.

## 1. Hypotheses

Use positive a,e and ExactData(a,e,P): P a finite set of distinct primes other than 2,5, with

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1) 5^e prod_(p in P)p.

Ordinary children of p are all ordinary prime divisors of p+1. The exact balance gives closure, squarefreeness and unique parentage (including sources). Let M(p)=2^v2(p+1)5^v5(p+1). A critical vertex is a leaf, a branching vertex (at least two ordinary children), or an internal vertex with M(p)!=2. Thus a noncritical vertex has exactly one child c and p+1=2c. Write L for the total number of leaves, K for the number of internal vertices with M!=2, and r for the number of roots. Then the critical count is at most 2L+K-r. The graph/normalization facts come from existing checked results. No structural bounds on L,K are assumed in Sections 2–4.

## 2. Child-modulus ray cap (M)

For a pure upward ray starting at ordinary prime b, the j-th value is q_j=2^j(b-1)+1. If odd prime s divides b+1, then q_j=1-2^(j+1) mod s. If d=ord_s(2), the j=d-1>=1 value is divisible by s and strictly larger than s: s <= (b+1)/2 < b. Therefore at most d-2 upward edges can be taken. This uses a child factor, not just the starting prime modulus of K19. In particular a b with 5|(b+1) allows at most two pure upward edges (d=4). A Mersenne prime b=2^h-1 (h>=2) allows at most h-1 pure edges, since q_h is a proper multiple of b. For general b the self-modulus ord_b(2) also gives a finite bound.

If b is critical and b<=H (H>=2), the pure upward stretch is at most floor((H+1)/4) edges: a mixed leaf or any 5-bearing b has cap 2 and b+1>=10; a pure leaf has h-1<=2^(h-2)=(b+1)/4; otherwise an internal critical b has either M>=4 or at least two children, so one ordinary child s<= (b+1)/4 and d-2<=s-3. Consequently every vertex reached from such b by pure upward steps is <=

    C(H) = 1+(H-1)2^floor((H+1)/4).

This bound concerns only pure consecutive steps; it gives no bound on the number of exceptional steps.

## 3. Finite critical resolution for a fixed actual complete prefix (M)

Let S=P intersect [1,H], H>=2. Its ordinary children are wholly in S. Denote its roots by Rset (no parent within S), its root product by R, and its valuation sums by u,v. K29 gives F(S)=B/R with B=2^u5^v, F(S)=prod(1+1/p).

For a root b, form its pure upward ray list q_0=b,q_1,... until the first certified composite or excluded value 5. Also stop if a proposed new q_j<=H: if the actual extension occurred, this vertex would already be in the complete prefix, contradicting b being a prefix root (j=1 suffices). The self-modulus gives finite termination. Allowing unproved primes or incompatible independent rays in a list is a safe relaxation. Do NOT assume any visible root is a true source root.

If there is no critical vertex in (H,U], every new vertex in the cutoff prefix P intersect [1,U] must descend along unary M=2 steps until entering S, necessarily at a prefix root. Strict descent and unique parentage give disjoint consecutive stretches from those roots. Thus each actual enlarged prefix has one of the finitely many choices of ray lengths j_b. Its abundance is

    F_j = 2^(u+sum j_b)5^v / prod_b q_(j_b).

This follows also by telescoping each new factor (q_i+1)/q_i=2q_(i-1)/q_i. A choice with F_j>=2 is impossible. The remaining choices are a finite superset of actual prefixes. In each, the actual exponents satisfy a>=u+sum j_b and e>=v. Additional known lower bounds, e.g. e>=41, may be applied.

For B'/R'=F_j<2 put d=2R'-B'>0. For base b0 in {2,5}, the function t(z)=2z/(z+1) increases for z>0. The strictly positive gap t(b0^h)-F_j is equivalent to d*b0^h>B'. The least such h above the indicated exponent lower bound gives an exact positive minimum. Let delta(S,H)>0 be the smallest gap over both bases and every retained length choice. Finite computation by integer multiplication and Fraction comparison suffices. If no choice is retained, the prefix is already impossible.

K25: for T=2^m, F(P)-F(P intersect [1,T]) <= (4(m+1)^2+8)/2^m. The source targets t(2^a),t(5^e) are both strictly greater than F(P) for positive exponents. Their respective excesses over F(P) are <=2/5^e and <=2/2^a. If max(a,e)>=m, choose the target whose other exponent is at least m. Then its excess over F(P intersect [1,2^m]) is <=(4(m+1)^2+10)/2^m.

Choose m with 2^m>H and this last bound < delta(S,H). If no critical vertex occurs in (H,2^m], the enlarged prefix is one of the enumerated choices and contradicts delta. Therefore

    max(a,e)>=m => exists critical p with H<p<=2^m.

This is a count-free local critical-event resolution, unlike the vertex-only K30 or global-L-dependent K20. It does not show that the critical-event recursion terminates.

## 4. Consequences (M)

For an exact-solution sequence with max(a,e)->infinity, extract a diagonal subsequence on prime membership (every finite prefix eventually constant). For any H, its stabilized prefix S yields a fixed m by Section 3. The finite interval (H,2^m] must eventually contain a critical vertex, and critical status of an included prime is determined by its entire successor factorization, not by its parent or the sequence index. Hence the limiting support contains a critical vertex above every H. If this limit has finitely many leaves, every descendant-closed finite prefix has at most that many leaves, so the number of branching vertices is bounded by that number. Therefore either the limiting support has infinitely many leaves or it has infinitely many internal exceptions. This is stronger in quantifier form than merely global L+K tending to infinity: complexity cannot all escape outside every fixed prefix. It does not rule out those infinite limits.

A sharpened conditional explicit bound (not a replacement for checked K20): assume actual L<=L0, K<=K0, L0>=1. In a critical-free interval (H,U], every vertex <=U is <=C(H) by Section 2 and downward descent to a critical vertex <=H. The root product of this prefix is <=C(H)^L0 since roots <= leaves. Use the existing bounded-leaf abundance tail <=4L0/U (chain partition) and K30's uniform root gap >=1/(4R^2). Set

    H_0=2, H_(i+1)=(16L0+9) C(H_i)^(2L0).

If max(a,e)>=ceil(log2 H_(i+1)), the tail plus source error is <=(4L0+2)/H_(i+1)<1/(4 C(H_i)^(2L0)), contradiction for a critical-free interval. Original H2 has both source forests nonempty by K08/K09, hence r>=2. There are at most 2L0+K0-2 critical vertices; applying the disjoint interval argument gives

    max(a,e) < ceil(log2 H_(2L0+K0-1)).

This uses actual root products rather than C(H)^C(H); the recurrence is single-exponential in H for fixed L0. It is still conditional on the very structural bounds that remain unproved, and is not yet Lean-checked. No large numerical tower was evaluated.

## 5. Exact runs (C)

Run with Python 3 standard library:

    python critical_resolution.py conditional_inputs.json > result.json
    python verify_certificate.py result.json conditional_inputs.json

The input JSON reproduces the 68/69 lists extracted from the earlier hash-pinned ZIP; it is explicitly conditional, not a complete H2 search. The original ZIP can also be passed directly. Both formats gave byte-identical result.json, and two original ZIP runs agreed. The independent verifier uses trial factorization, directly multiplies the abundance factors, checks every stopping witness, checks coverage of all eligible critical primes <=100000, and recomputes discrete gaps for every possible prefix choice.

- 37,446 rational-gap regression cases; 11 cutoff controls of genuine (a,e)=(18,4) (outside e>=41).
- 6,865 eligible critical start primes <=100000 (exclude 2,5, ordinary-square p+1 and unary M=2). All have stopping certificates. Upper endpoints for H=100,1000,10000,100000 are respectively 313,3313,109441,1334881; maximum pure-edge counts are 2,2,4,6. These are bounds for a relaxed set of local starts, not assertions of actual solutions.
- Conditional 68-prime prefix at H=227903678: all 27 root rays blocked immediately by complete-prefix information; 50 critical vertices already present. First new vertex must be critical. New count-free resolution m=40 (2^40); this is weaker than earlier specialized first-extra-prime cutoff, not a new branch closure.
- Conditional 69 branches with S union {p} at H=p: 57 have only zero-length pure choices, 12 have possible pure extensions. There are 83 total length choices, 82 retained. In branch p=255948799, adding its pure parent 511897597 makes F>2 (excess approximately 2.945457075368285e-9; comparison exact), so that particular extension is excluded, not the branch itself. 58 branches therefore require next new vertex to be critical. Other possible pure extensions have at most two edges. Critical-event cutoffs have m in [40,44]. All 69 original branches remain unresolved.

No Fermat pseudoprime pass is used as a primality certificate. A stop is justified by an actual divisor or the known complete-prefix/excluded-prime condition. The independent checker verifies completeness of this relaxed finite enumeration, not the earlier global conditional prefix derivation.

## 6. Lean and remaining scope

`Erdos1052CriticalResolution.lean` contains eight standalone arithmetic declarations (ray identity, child/self divisibility, 5/Mersenne specializations, monotone target, positivity criterion, gap monotonicity), with no added axioms or placeholders. Candidate only: Lean/lake and the pinned Mathlib environment were not present here. Run `lake env lean /path/to/Erdos1052CriticalResolution.lean` in the pinned environment, checking the eight axiom reports. Actual-forest lifting, finite enumeration correctness, and the conditional explicit recurrence in this note are paper proofs and have not been kernel-checked here. Existing K19, K20, K25, K29, K30 are referenced, not claimed as new.

The decisive remaining gap is to prevent an infinite limiting forest with infinitely many leaves or internal exceptions, or uniformly bound the number of critical-event resolutions. The global absolute bound for a in the original H2 remains unproved. Future work should combine the local critical-event constraints with exact source arithmetic, not merely increase numerical cutoff sizes.
