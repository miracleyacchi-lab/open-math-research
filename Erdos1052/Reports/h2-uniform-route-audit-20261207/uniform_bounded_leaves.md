# Fixed-leaf child of Erdős 1052: source-sensitive proof attempt

Date: 2026-12-07 JST. Status: no unconditional proof of the arbitrary-L child. This note records a targeted attempt and the exact obstruction; the low-leaf corollaries below are inherited, not new progress.

## 1. Exact object

The submitted reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2` defines its second child as follows: for every L0 there is a K0 such that all n satisfying every premise of the original H2 and having at most L0 actual leaves have at most K0 actual internal vertices whose complete multiplier is not 2. A leaf means C(p)=empty, where C(p) is the complete ordinary-prime factor set of p+1. An internal exception means C(p) nonempty and M(p)=2^h(p)5^w(p) != 2. In particular pure multipliers 2^h with h>=2 count as exceptions. Source e parity is unrestricted.

Exact balance is

(E) (2^a+1)(5^e+1) product_(p in P)(p+1) = 2^(a+1)5^e product_(p in P)p.

P consists of distinct primes outside 2 and 5. Each ordinary prime has exactly one supplier, so the complete ordinary support is a forest. For each p, p+1=2^h5^w product_(q in C(p))q, h>=1, w>=0. Consequently sum_P h=a and |P|<=a, hence K<=a. Conversely the accepted reduction bounds a from L,K. Thus at each fixed L0 the requested child is equivalent to bounding a on that leaf-bounded part of the original domain. It is not a purely combinatorial bounded-branching assertion.

Source for the accepted reduction: local `assigned_h2_live_R2.lean`, in particular the explanatory header, `ForestCore.bounded_complexity`, and literal child definitions at the end. Official PR https://github.com/lefttosolve2/open-math-agents/pull/169273 . No new Lean run was performed here.

## 2. What fixed L actually buys

In any finite forest, sum over internal vertices of (number of children - 1) plus the number of roots equals L. Therefore branch vertices are bounded by L-1, and a child-selected ascending path partition uses exactly L paths. Along any selected path, even at a branch,

p_next = m p - 1, m >= 2,

where m may absorb siblings. After all branch vertices of an infinite bounded-L limit have been passed, each remaining ray has multiplier 2^h5^w. The total number of exceptional unary steps on those rays is not bounded by this counting identity.

A bounded-L diagonal limit is indeed a finite core with finitely many rays: every node has a finite descendant set because labels strictly decrease downward; every component contains a leaf; a finite selection of L+1 distinct branches would already contradict the finite branch-count identity after closing descendants. Hence there are at most L leaves and L-1 branches in the limit. This structural conclusion does not exclude two or more infinite unary rays.

## 3. Exact residual calculation for finitely many rays

Take a finite complete closed prefix with root primes p1,...,pr, R=product p_i, and telescoped numerator M=2^H5^W, so F=M/R. Suppose it is a prefix of finitely many continued paths with limiting product T=U/V>F, in lowest terms. Define

Delta = U R - V M > 0.

If root p_i is updated to m p_i-1, the other-root product is B_i=R/p_i. Then

R' = m R - B_i, M'=m M,
Delta' = m Delta - U B_i.                         (1)

The exact cancellation in (1) must be retained. It does not have an upper bound depending only on r.

For any ascending path from a prime p, normalized telescoping gives future path contribution at most p/(p-1). Therefore

T/F <= product_i p_i/(p_i-1),

and consequently

0 < Delta <= U (R - product_i(p_i-1)).            (2)

For r=1, (2) is the bounded integer interval 1<=Delta<=U. This is precisely the finite-state mechanism used in the existing one-path irrationality/rational-gap argument. For r>=2, both the upper bound in (2) and the subtractive cofactor U B_i in (1) depend on unbounded root values. For r=2, the upper bound is U(p1+p2-1). Replacing it by a constant depending only on r would be a new arithmetic assertion, not a consequence of bounded L.

Neither (1) nor (2) is claimed to prove that a bound is impossible for genuine H2. They identify why the one-path proof does not induct on the number of paths.

## 4. Prior work checked and discarded repetitions

The full `two-path-witness-20261205/PROOF.md` was read at immutable commit 45b6386f5f918304fb1be094d5bc46b4e70890ed, blob fc319982266a23fc49a34201018c1bc1c04f5985:
https://github.com/miracleyacchi-lab/open-math-research/blob/45b6386f5f918304fb1be094d5bc46b4e70890ed/Erdos1052/Reports/two-path-witness-20261205/PROOF.md

That report already proves an effective, two-sided gap for one arbitrary-multiplier prime path, and a finite prefix plus at most one path. It proves that large-a actual E supports need two disjoint high paths uniformly in e and X. It does not assert a finite-path gap for arbitrary fixed width.

The complete weighted-monomial report, blob 7972433074d42820ea9965874503df5765acccd5, was also read. Even under the additional assumptions of bounded X, bounded L and genuinely nested binary source forests, its normalized ray limits can have all proper subproducts transcendental while their full product is rational. No contradiction follows merely from the irrationality or transcendence of individual path limits. Source:
https://github.com/miracleyacchi-lab/open-math-research/commit/7866913a47d8d1f8e58ab940358199e2039d2f63

The fresh shared ledger was fetched at blob 5c1c7ec75f28a40f5344d1910e46efa69bfaa7de. A tempting low-leaf corollary is not new: 8 does not divide e, so the five-source forest contains the fixed complete component {3}, {7,13}, or {79,157,313} according to v2(e)=0,1,2. Combining this with the two-high-path theorem closes L<=2 for large a. However ledger K07-K09 already prove stronger facts: binary L2>=3, five L5>=2, hence total L>=5 throughout the target range. This attempt is therefore discarded as duplicated progress.

The earlier K11 divisor-count theorem already bounds tau(oddpart(e)) by five-source leaves. At fixed L this still permits unbounded prime odd parts; it is not an exponent bound.

## 5. Why source arithmetic remains indispensable

The full equations

5^c R2 = 2^a+1,   2 R5 = 5^e+1,

together with complete 2,5-smooth rows and unique ordinary supply, are stronger than an arbitrary finite union of prime paths. A source root with a fixed ordinary child product can be treated by fixed-base gcd estimates, but bounded L does not freeze that product: it may be a single prime moving along an arbitrarily long unary path. Applying a fixed-base theorem uniformly to these moving primes is unjustified.

An independently reviewed construction, `uniform_multi_path_attempt.md`, uses Haynes-White Theorem 1.6 to produce a fixed finite prefix and 220 fixed arbitrary-multiplier prime paths whose abundance tends to 2. That construction does not retain complete 2,5-smooth rows or unique ordinary supply: every multiplier is divisible by 3, and distinct added rows repeatedly supply 3. The full all-size construction was independently checked in `uniform_multi_path_review.md`. It rules out the proposed broad finite-path-gap extension and strengthens the reason to focus on full source arithmetic. This is a refutation of a proof relaxation, not of either submitted child.

## 6. Scope of this attempt

No uniform K0(L0), a bound for arbitrary L0, absolute X cap, or original-H2 proof was obtained. No finite H2 exclusion was computed. No official submission or assignment change was made. The useful result of the attempt is the exact many-root residual formulation and the identification of assumptions that a successful source-sensitive proof must actually use; these are not advertised as solving the child.

