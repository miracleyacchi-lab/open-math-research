# Arbitrary forests: a Kruskal extraction and the source-compatibility obstruction

2026-12-07 JST. Independent attempt by `/root/continuation_audit`.

**Result.** A genuine structural relation can be forced in an arbitrary hypothetical infinite fixed-exponent family: after extraction, its binary forests admit weighted tree embeddings that preserve every positive five-charge. No bound on the number of edited vertices is assumed. The relation is weaker than literal inclusion of prime supports, however, and neither the source functional nor its integer defect is monotone under it. A second proposed route, extending the finite coefficient state of one path to an arbitrary frontier, fails at an explicit step in a genuine exact balance. For every actual endpoint with a=2s, odd s≥3, the first reverse coefficient also has an unconditional lower bound growing exponentially in s, regardless of which source root is expanded first.

These findings do not prove fixed-e finiteness, an absolute transfer bound, or H2. The purpose here is to test a general structural proof, rather than add exponent exclusions or assume a bound on forest complexity.

## 1. Exact setting

Assume positive integers a,e and a finite set P of distinct primes outside {2,5}, satisfying

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

The assigned H2 is the unchanged declaration with Git blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`. In particular, its actual domain includes even e≥41. All countermodels below are identified by their exact scope; none is asserted to satisfy that H2 domain.

Ordinary prime valuation one gives intrinsic disjoint binary and five-source forests D2,D5. Every ordinary vertex has its complete row

\[
p+1=2^{h(p)}5^{w(p)}\prod_{q\in C(p)}q,
\qquad h(p)\ge1,\quad w(p)\ge0.
\]

Children are smaller than parents, and each child has at most one ordinary parent. Put H(S)=Σ_{p∈S}h(p), W(S)=Σ_{p∈S}w(p), and F(S)=∏_{p∈S}(1+1/p).

At fixed e, the complete D5 is fixed. Consequently

\[
Y=H(D_5),\quad X=e-W(D_5),\quad T=5^X/2^Y
\]

are fixed, with Y≥1 and 1<T<2. Writing c=v5(2^a+1), every actual binary endpoint satisfies

\[
H(D_2)=a-Y,\qquad W(D_2)=X-c,
\qquad (1+2^{-a})F(D_2)=T. \tag{1}
\]

No assumption about nesting or bounded edits has been made.

## 2. A valid unrestricted tree-extraction lemma

### Definition of the comparison relation

Add an artificial root * above all component roots of a finite ordinary forest. Orient the edges away from *, toward smaller ordinary labels. Give the outgoing edges at each vertex any fixed order, for instance the order of the numerical child labels. This makes a finite structured rooted tree.

Label * by a separate symbol, comparable only with itself. Label an ordinary vertex p by

\[
\lambda(p)=(p,h(p),w(p))\in\mathbb N^3,
\]

ordered componentwise. A permitted embedding is an injective homeomorphic embedding of the structured trees, preserving edge orientations and child order, whose labels can only increase. Thus an old edge can map to a path and an old prime can map to a different, larger prime. This is not a divisibility relation between prime labels.

The primary theorem used here is J. B. Kruskal, *Well-quasi-ordering, the Tree Theorem, and Vázsonyi's conjecture*, Transactions of the AMS 95 (1960), 210–225, §2, pp. 211–212:

[Original journal PDF](https://www.ams.org/tran/1960-095-02/S0002-9947-1960-0111704-1/S0002-9947-1960-0111704-1.pdf#page=3).

Its labeled Tree Theorem applies to a well-quasi-ordered label set and the above orientation-preserving homeomorphic embeddings. The numerical product order on N³ is well-quasi-ordered; the addition of a separately colored singleton preserves that property. No primality theorem is being attributed to Kruskal.

### Proposition 2.1: preservation of all positive charges

Let S1,S2,… be any infinite sequence of finite complete ordinary prime forests with W(Sj) bounded. Then there is an infinite subsequence, and weighted tree embeddings between successive members, such that:

1. every matched label satisfies p′≥p and h(p′)≥h(p);
2. every matched five-charge is unchanged: w(p′)=w(p);
3. every unmatched new vertex has w=0.

For any preselected finite set B of primes, the subsequence can additionally be chosen so that every matched vertex whose old label lies in B is mapped to that very same prime label, and no other label is mapped to a member of B.

**Proof.** Since W(Sj) is an integer in a bounded range, pass to an infinite subsequence with constant total charge W0. Kruskal's theorem gives a well-quasi-order on the resulting structured trees.

Every infinite sequence in a well-quasi-order has an infinite forward nondecreasing subsequence. To see the necessary selection fact directly, if every index had only finitely many later comparable successors, one could recursively choose later indices outside the finite union of all previously forbidden successor sets. This would construct a bad sequence, contradicting the well-quasi-order property. Thus some index has infinitely many later successors; repeat inside that infinite set.

For one of the resulting embeddings f:S→S′,

\[
W_0=\sum_{p\in S}w(p)
\le\sum_{p\in S}w(f(p))
\le\sum_{q\in S'}w(q)=W_0.
\]

All summands are nonnegative integers. Equality of the outer sums forces equality at every matched charge and zero charge at every unmatched vertex. The other coordinate inequalities are part of the label order.

To freeze a finite B, replace the label space by a finite disjoint union: one dedicated singleton color for each p∈B, and the previous numerical product order for labels outside B. Include the separate artificial-root color. This remains a well-quasi-order. The same proof applies and gives the required literal matching on B. ∎

### Corollary for a hypothetical fixed-e family

If actual fixed-e endpoints have unbounded a, pass to a sequence with a increasing. Since 0≤c≤X, pass further to constant c. Then W(D2)=X−c is constant, and Proposition 2.1 applies to the complete binary forests.

Thus a structural comparison really can be forced without a uniform edit budget. Every positive-charge vertex is accounted for by the embedding. But a matched charged vertex can change its prime value; preserving w does not mean preserving the vertex as an arithmetic factor.

The same argument does not provide the charge-preservation conclusion in an unbounded-X family, where the total W need not stabilize.

## 3. Why the extracted embedding does not give a forbidden arithmetic relation

### 3.1 The ordinary abundance has opposite responses to allowed embeddings

Consider the following genuine pure forests:

\[
A=\{7\},\qquad B=\{7,13\},\qquad C=\{31\}.
\]

Their complete rows are

\[
7+1=2^3,\qquad13+1=2\cdot7,\qquad31+1=2^5.
\]

All ordinary labels are prime, all five-charges are zero, and supply is unique. With the artificial root included, A embeds into B by fixing 7 and subdividing the artificial-root edge through 13. It also embeds into C by sending label (7,3,0) to (31,5,0). Nevertheless,

\[
F(B)=\frac{16}{13}>\frac87=F(A),
\qquad F(C)=\frac{32}{31}<F(A). \tag{2}
\]

Hence neither monotonic direction for F follows from the weighted embedding relation. This is a counterexample to that proposed intermediate lemma, not to any statement about actual terminal solutions.

### 3.2 Even literal inclusion does not make the exact source functional monotone

For a fixed Y define

\[
\Psi_Y(S)=\left(1+2^{-Y-H(S)}\right)F(S).
\]

The terminal condition in (1) is ΨY(D2)=T. Set Y=2 and use pure forests disjoint from the fixed five-source forest {3}. Direct computation gives

\[
\Psi_2(\{7\})=\frac{33}{28},
\qquad
\Psi_2(\{7,13\})=\frac54>\frac{33}{28}. \tag{3}
\]

On the other hand, 127 is a prime leaf with 127+1=2⁷, and

\[
\Psi_2(\{7,127\})
=\frac{4097}{3556}<\frac{33}{28}. \tag{4}
\]

Both comparisons are literal inclusions, hence also permitted weighted embeddings, and both fix the old prime 7. For the target T=5/4, all three forests have positive integer defect

\[
\Delta(S)=5R(S)-2^{2+H(S)}:
\qquad 3, 1, 349,
\]

respectively. Here R(S) is the product of the component roots. The forest {7,13} is the actual binary endpoint of a=6,e=1. The other forests are only local prefixes with positive defect; no actual completion of {7,127} is asserted.

These computations show why an order argument must use more than positivity of the defect, genuine primality of the local labels, and numerical increase under embeddings. The terminal equation is not an order-monotone predicate on that larger class.

### 3.3 Exact prime identity is a different label order

If an embedding preserves every prime label literally, its image immediately gives S⊆S′. For any old ordinary parent and child already present in both forests, the edge itself is determined by factorization of p+1; it cannot be replaced by an arbitrary arithmetic substitution.

However, the infinite set of ordinary prime labels with the equality order is not a well-quasi-order: a sequence of distinct primes is an antichain. Ordering prime labels by divisibility has the same problem, because divisibility of primes is equality. Therefore the label hypothesis required for the straightforward Kruskal application is lost when it is strengthened in this way.

This does not prove that the special class of actual H2 forests fails to be well-quasi-ordered under a stronger relation. It proves that Kruskal's theorem with the stated generic label alphabet does not establish that stronger assertion. Establishing it for actual endpoints would itself be an additional arithmetic theorem.

### 3.4 Freezing every fixed cutoff is not freezing an entire chosen endpoint

Proposition 2.1 has the quantifier pattern

\[
\forall\text{ fixed finite }B\quad
\exists\text{ a suitable subsequence/embedding}.
\]

It does not assert that one can choose an old endpoint S first and then force a later embedding to fix every prime of S, or every prime below a cutoff depending on that endpoint's exponent a.

The logical difference already appears for increasing singleton sets {rj}. For every fixed cutoff B, infinitely many of these sets lie entirely above B, and numerical-order embeddings are available there. No two distinct singleton sets have literal inclusion. This is only an abstract quantifier countermodel; it is not a sequence of complete prime forests or (E) solutions.

Thus freezing all primes up to a source-dependent scale, such as 2^(a/2), would require an additional uniformity assertion. The WQO extraction does not supply it.

## 4. The exact coefficient update on an arbitrary root frontier

The one-path finite-state idea suggests retaining a bounded integer coefficient in a shifted power. The correct update makes the obstruction explicit.

Expand an actual binary forest from its source downward. At an intermediate stage, let R be the product of the current ordinary frontier labels. Let the already expanded rows have total dyadic charge H0 and five-charge W0, and put

\[
C=5^{c+W_0},\qquad t=a-H_0.
\]

The remaining unexpanded forest is downward closed, so t≥Y≥1 and C≤5^X. Its abundance is

\[
F_{\rm rem}=\frac{2^{t-Y}5^{X-(c+W_0)}}{R}<T,
\qquad\frac{T}{F_{\rm rem}}=\frac{CR}{2^t}>1.
\]

Its exact source defect can therefore be written

\[
\boxed{CR=2^t+d,\qquad d\text{ a positive odd integer}.} \tag{5}
\]

Initially C=5^c,t=a,d=1. At the empty frontier, R=1,C=5^X,t=Y and d=5^X−2^Y.

Now expand a frontier root p, put B=R/p, and use its complete row

\[
p+1=2^h5^wQ.
\]

The new frontier product is R′=BQ=(R+B)/(2^h5^w). Consequently

\[
\boxed{
C'=C5^w,\qquad t'=t-h,\qquad
d'=\frac{d+CB}{2^h}.} \tag{6}
\]

The quotient is an integer: h≤t along an actual expansion, and both CR+CB and 2^t are divisible by 2^h. This is the top-down form of the inherited common-core defect identity, not an independent replacement for it.

When there is only one frontier label, B=1. If d≤C, then h≥1 gives d′≤C≤C′. This is the bounded coefficient mechanism of a single path. In a growing frontier, B is the product of the other roots. No bound on B follows from the inequality C≤5^X alone.

### Proposition 4.1: the candidate state range d≤5^X fails for every first expansion in a genuine balance

Use the known exact endpoint a=18,e=4 with

\[
P=\{3,7,11,13,19,37,79,109,157,313\}.
\]

Its five-source forest is {313,157,79}, with rows

\[
313+1=2\cdot157,
\quad157+1=2\cdot79,
\quad79+1=2^4\cdot5.
\]

Hence Y=6, W(D5)=1, X=3. Its binary source is

\[
2^{18}+1=5\cdot13\cdot37\cdot109.
\]

Together with the three binary-root rows in the table below, the remaining rows are 3+1=2², 7+1=2³, 11+1=2²·3, and 19+1=2²·5. Thus the displayed rows account for all of P, give H(P)=18 and W(P)=3, and give each ordinary label exactly one supplier from the sources or rows. With 5⁴+1=2·313, these factorizations verify (E) by cancellation.

Initially C=5,d=1 and R=13·37·109=52429. The possible first expansions are precisely the three source roots:

| Expanded root p | Complete row | Other-root product B | New d′ |
|---:|---|---:|---:|
| 13 | 13+1=2·7 | 37·109=4033 | (1+5·4033)/2=10083 |
| 37 | 37+1=2·19 | 13·109=1417 | (1+5·1417)/2=3543 |
| 109 | 109+1=2·5·11 | 13·37=481 | (1+5·481)/2=1203 |

Every one exceeds 5^X=125. Thus no choice of the first root preserves this proposed state range. All labels are genuine primes and the starting configuration is an actual (E) endpoint. It lies outside the assigned H2 because e=4.

This is a counterexample to the particular inference that the single-path coefficient range remains valid for arbitrary frontiers. It does not disprove the existence of some larger bound depending on X, nor does it supply an infinite family. Proving such a larger bound for all actual frontiers would be a new obligation.

### Proposition 4.2: an all-size lower bound at the first expansion

This corollary was supplied by the parent and independently checked here. It uses the inherited signed-source factorization and the exact update (6).

Let an actual endpoint have a=2s, where s≥3 is odd. For every possible first ordinary source root p, the first reverse coefficient satisfies

\[
\boxed{d'\ge 2^{s-1}-2^{(s-1)/2}+1.} \tag{7}
\]

**Proof.** The two positive odd factors

\[
A_\pm=2^s\pm2^{(s+1)/2}+1
\]

satisfy \(A_-A_+=2^{2s}+1\) and are coprime: their difference is a power of 2. Every prime p dividing the binary source therefore divides one of them and obeys p≤A+.

Moreover (2^s)²≡−1 modulo p. Since p is odd, the order of 2^s modulo p is four, so 4 divides p−1. Thus h(p)=v2(p+1)=1.

Initially d=1, C=5^c and B=R/p=(2^a+1)/(5^c p). Formula (6) gives

\[
d'=\frac{1+5^cB}{2}
=\frac{1+(2^a+1)/p}{2}
\ge\frac{1+A_-}{2}
=2^{s-1}-2^{(s-1)/2}+1.
\]

This proves (7) for every first-root choice. ∎

Both signed factors exceed one for s≥3 and are coprime, so they cannot both be powers of 5; an ordinary root exists. No bound on e, X, number of roots, or subsequent expansion order was used.

Consequently a hypothetical fixed-X family with a=2s→∞ in this signed class would force the maximum reverse coefficient of every root-by-root expansion schedule to tend to infinity already at its first step. A uniform schedule bound depending only on X is therefore an additional finiteness assertion in this class, not a consequence of the terminal equation alone. The result neither constructs such a family nor treats all possible dyadic classes of a.

## 5. What the general route would still have to prove

There are now two exact alternatives, neither completed here.

1. **Strengthen the arithmetic effect of weighted embedding.** Proposition 2.1 provides comparable forests with exact charge matching. One would need an additional theorem showing that arbitrarily many such actual terminal forests cannot coexist, while allowing matched prime labels to change. The local monotonicity assertions tested in Section 3 are false.
2. **Control the full frontier state.** Formula (6) retains the exact source equation, but introduces the uncontrolled other-root product B. A finite-state argument must bound the genuinely sufficient state for arbitrary frontiers. The single-path range is explicitly false by Proposition 4.1.

The one-path coefficient investigation was compared with the inherited two-path-witness result: original blob `fc319982266a23fc49a34201018c1bc1c04f5985`, commit `45b6386f5f918304fb1be094d5bc46b4e70890ed`. The parent recovered its uniform rational-gap result for arbitrary genuine prime paths with multipliers at least two. Therefore no one-path finiteness statement is presented here as new or as progress beyond that earlier result.

The previous support-antichain theorem concerns literal prime-support inclusion, not the numerical weighted embeddings supplied by Kruskal. The previous compactness arguments likewise do not turn these embeddings into nested actual endpoints. No assumption of bounded prime support, bounded number of pure vertices, or bounded edit count has been inserted into the extraction lemma.

## 6. Verification and conclusion

The proof of Proposition 2.1 is a direct application of the original labeled Tree Theorem plus the displayed charge-conservation argument. The counterexamples use exact small integer factorizations and rational identities, not a search cutoff. Formula (6) follows by algebra from the full source equation. Proposition 4.2 holds for every signed exponent in its stated class and is not inferred from finitely many examples.

No arbitrary-support finiteness theorem is proved. The forced WQO relation has been identified precisely, and two proposed ways of turning it into a contradiction have been tested and fail at the stated steps. This leaves the requested general H2 proof unresolved.

The application of Kruskal in Proposition 2.1 and the frontier recurrence in Section 4 were independently reviewed by `/root/edit_rigidity`, who found no gap. The parent independently derived Proposition 4.2, and its arithmetic and quantifiers were checked here.

No remote mutation, new finite exclusion catalogue, or Lean invocation was performed.
