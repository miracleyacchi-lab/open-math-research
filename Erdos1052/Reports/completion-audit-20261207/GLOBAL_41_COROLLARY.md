# Global 41 exclusion: recovered theorem and all-exponent corollary

Date: 2026-12-07 JST. Status: mathematical proof with an independently reproduced exact finite certificate and an analytic infinite tail; not checked in Lean. Neither the exact H2 uniform bound nor Erdős #1052 is proved here.

## 1. Domain and attribution

Let `a,e >= 1` and let `P` be a finite set of distinct odd primes other than 5. Assume the exact equality

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

The historical result being recovered is **Theorem A** of
`Erdos1052/Research/undated/global-followup/erdos1052_global_followup_proof.md`,
Git blob `44ede3b6859dab5d38731eff84aac547d54fc6b7`, read at immutable commit
`ec566b34c935bbeb849c31239d39ec2ebd814e8f`:

[Original proof](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Research/undated/global-followup/erdos1052_global_followup_proof.md).

It proves that `41` is absent for `a >= 6, e >= 3`. That result is from the earlier work, not a new theorem of this report. The present report reproduces its certificate independently, supplies the automatic `a >= 6` observation, handles `e=1,2`, and applies the conclusion to a previously retained local probe. No historical novelty is asserted for these elementary corollaries.

## 2. Elementary consequences of (E)

For every ordinary prime `q != 2,5`, its total exponent on the left of (E) is one if `q in P`, and zero otherwise. Consequently:

- Every ordinary successor of `p` (a prime `q != 2,5` dividing `p+1`) belongs to `P` and occurs in `p+1` with exponent one.
- An ordinary prime has at most one supplying parent or source. In particular, it cannot occur in both sources, or in a source and a successor.
- A successor is smaller than its parent: `p+1 >= 2q`.
- Since `v2(5^e+1)=1`, taking the 2-adic valuation of (E) gives
  \[
  a=\sum_{p\in P}v_2(p+1). \tag{1}
  \]

If `41 in P`, its factorization `41+1=2*3*7` forces `3,7 in P`. Their 2-adic contributions, together with that of 41, are `2+3+1=6`; thus (1) already forces `a >= 6`. The unique supplying parent of both 3 and 7 is 41. Every ordinary prime outside `{3,41}` must be `1 mod 3`, since any second prime `2 mod 3` would supply a second factor of 3.

## 3. Independent finite prefix certificate

Take `B=1000`. Trial division is sufficient to factor every integer used in this finite certificate. In increasing order, retain each ordinary prime `p <= B` satisfying `p=3`, `p=41`, or `p=1 mod 3` only when all its ordinary successors have exponent one, have previously admitted complete descendant closures, and those closures are pairwise disjoint. Remove a candidate whose closure contains 7 unless it is 7 itself or its closure passes through 41.

These conditions are necessary for an actual support containing 41. The computation does not assert that every retained set is an actual support of (E).

There are 27 retained primes. Their undirected ordinary-successor components are the following. For each component, enumerate every subset closed under successors, allowing at most one parent for each ordinary prime. Force 3,7,41 in their component.

| Component | Feasible subsets | Product-maximizing subset | Maximum product | Maximum roots |
|---|---:|---|---:|---:|
| 3,7,41,163,409 | 3 | 3,7,41,163 | 256/163 | 1 |
| 19,37,73,151,379,607,739,757 | 9 | 19,37,73 | 80/73 | 1 |
| 31,61,487,619,991 | 6 | 31,61,487 | 512/487 | 1 |
| 79,157,313,631 | 5 | 79,157,313 | 320/313 | 1 |
| 127 | 2 | 127 | 128/127 | 1 |
| 199,397 | 3 | 199,397 | 400/397 | 1 |
| 499,997 | 3 | 499,997 | 1000/997 | 1 |

The total is 31 feasible component subsets. The product of the seven maxima and the sum of the root maxima give

\[
F(P\cap[1,B])\le
L=\frac{171798691840000000}{91174449403139467},
\qquad r_B\le7, \tag{2}
\]

where `F(S)=product_{p in S}(1+1/p)` and a prefix root means a vertex with no parent **inside the prefix**. Such a vertex may have a large parent; no source assumption is imposed on it.

## 4. Infinite tail, without a prime-size cap

For each ordinary vertex above B, follow successors downward until reaching the first small vertex or a terminal leaf. Ancestors of any fixed vertex form a unique upward path. Along an edge `p -> q`,

\[
p-1\ge2(q-1).
\]

If a path first reaches a small vertex `q <= B`, then q is a prefix root, since a small parent would conflict with its large parent. Starting at its first large parent r, the reciprocal sum of the upward path is at most `2/(r-1) <= 2/B`. Thus these paths contribute at most `2r_B/B`.

Any remaining terminal leaf `ell > B` satisfies

\[
\ell+1=2^h5^w,\qquad h\ge1,\quad w\ge0.
\]

Because `ell=1 mod 3`, `h+w` is odd. Its full ancestor path contributes at most

\[
\frac{2}{\ell-1}\le\frac4{\ell+1}.
\]

Counting all smooth candidates, including composite ones, is an upper bound. The union of the paths covers every large vertex; overlaps only increase the bound. Hence

\[
\sum_{p>B,\ p\in P}\frac1p
\le\frac{2r_B}{B}+T(B),
\qquad
T(B)=4\sum_{\substack{h\ge1,w\ge0\\h+w\text{ odd}\\2^h5^w>B}}
\frac1{2^h5^w}. \tag{3}
\]

For each w, the permitted h form a geometric series with ratio 1/4. Once `2*5^w>B`, the two w-parity series have ratio 1/25. These are analytic infinite sums, not truncated numerical estimates. The independent program recomputes them as exact fractions and obtains

\[
T(1000)=\frac{2303}{144000},\qquad
\beta=\frac{14}{1000}+T(1000)=\frac{4319}{144000}<1.
\]

For nonnegative `x_i` with sum at most beta, `product(1+x_i) <= 1/(1-beta)`. Applying this to the reciprocals in (3), together with (2), gives

\[
F(P)\le\frac L{1-\beta}
=\frac{24739011624960000000000}{12735338267079923890027}
<\frac{1600}{819}. \tag{4}
\]

But (E) requires

\[
F(P)=R(a,e):=\frac{2^{a+1}}{2^a+1}\frac{5^e}{5^e+1}.
\]

Both factors increase with their exponent. For `a>=6,e>=3`,

\[
R(a,e)\ge R(6,3)=\frac{1600}{819},
\]

contradicting (4). This recovers the historical Theorem A for unrestricted prime sizes, depths and exponents in its stated range.

## 5. All-positive-exponent corollary

**Corollary. Every exact (E) with a,e positive satisfies `41 notin P`.**

If `e>=3`, the preceding proof applies because `41 in P` itself forces `a>=6` by (1). If `e=1`, the source `5+1=6` supplies 3, as does `41+1`, contradicting ordinary multiplicity one. If `e=2`, the source `5^2+1=26` forces 13 into P, and both `13+1=14` and `41+1=42` supply 7, again a contradiction. These cases exhaust all positive e.

**Corollary. Every exact (E) with a,e positive satisfies**

\[
v_5(2^a+1)\le1,
\qquad a\not\equiv10\pmod{20}. \tag{5}
\]

Indeed, the powers of 2 modulo 25 have period 20, and the sole residue giving -1 is 10. If `25 | 2^a+1`, then `a=10t` for an odd positive t. The identity `x+1 | x^t+1` for odd t, with `x=2^10`, yields

\[
25\cdot41=2^{10}+1\mid2^a+1.
\]

Thus 41 would be an ordinary source prime and would belong to P, a contradiction. Conversely `a=10 mod 20` forces this same forbidden divisor.

**Application to the retained probe.** The earlier local path used

\[
a_*=2173610=10\cdot217361,
\qquad199\longleftarrow6520831\longleftarrow13041661.
\]

Since `a_*=10 mod 20`, no finite P and no positive e can extend this exponent to exact (E). The proof does not need to factor the very large `2^a_*+1` or decide the legality of its full ordinary closure. The local path can remain arithmetically valid while its completion to (E) is impossible. Earlier reports correctly marked the full source as unresolved locally; they must no longer be read as retaining this a as a possible full balance after the historical theorem is integrated.

## 6. Scope guards and verification

The source valuation `v5(2^a+1)` in (5) is **not** the whole cross charge X. If A is the binary-source forest, then

\[
X=v_5(2^a+1)+\sum_{p\in A}v_5(p+1).
\]

The summation is not bounded by (5). Thus neither a uniform X bound nor a uniform a bound follows from this corollary.

Nor may the odd-e assertion that 3 lies in the five-source forest be applied to even e. The exact known balance with `(a,e)=(18,4)` has the binary path `109 -> 11 -> 3`; indeed 109 divides `2^18+1`. In even e, `(5^e+1)/2=1 mod 3`; forgetting the leading factor 2 creates a false source-residue argument.

Executed checks:

- The historical verifier's `prove_41()` was rerun separately with `python -I -S`; its output is archived.
- `completion_41_independent.py` independently reconstructs the 27 primes, seven components, all 31 feasible component subsets, the exact geometric tail and the strict rational comparison. It also checks the small-exponent divisibility facts, the modulo-25 calculation, and three known exact E controls outside H2.
- The bounded-X and unbounded-X audits are separate statements. Their test outputs do not certify H2.
- No local Lean toolchain was run, no full theorem was formally verified, and no official submission is made by this report.

The original H2 still asks for one A bounding a over **all** its solutions, including even e. This result removes a genuine branch but does not establish that quantified statement.
