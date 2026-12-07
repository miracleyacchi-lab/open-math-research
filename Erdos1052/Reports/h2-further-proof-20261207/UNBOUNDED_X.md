# Unbounded-transfer continuation: exact source valuations and the remaining prime-exponent case

2026-12-07 JST. Research record for the exact assigned H2, not a proof of H2.

## 1. Scope and outcome

The exact target remains
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`,
whose saved declaration has Git blob
`b9ea54b770ec502f2dc5884bfa3e4178546b9985`.
It asks for one absolute upper bound on the binary exponent for **every**
admissible integer. The five exponent satisfies $e\ge41$, and even $e$
is included. Choosing a minimal binary exponent in each fibre would change
that quantifier and is not used here.

This continuation did not establish a general cap on $X$, $a$, $e$,
the number of ordinary primes, or the R2 complexity counts. Its rigorous
outputs are an exact elementary criterion for source valuation one
(Section 3), a precise reduction of that criterion in the still relevant
family $e=4q$ (Section 4), and a narrowly defined obstruction to covering
the five-exponent domain by finitely many fixed root probes (Section 5).
These are arithmetic derivations, not a claim of a new global obstruction
or a literature-wide priority claim. The distinction from actual solutions
is essential throughout.

The recent starting main commit was
`49dfa5bda75c1292b597832be3d9379ed29db6ed`. The parent independently handles
the 47 additional Fermat-level exclusions. Those exclusions are not counted
again here. The latest main ledger was not independently refetched in this
child turn; historical comparisons below use the saved ledger with blob
`e762e5346d7ef1c07f7f5304ae4c2e1db745387f` and the identified local primary
proofs. No archive-wide reproof is asserted.

## 2. Exact definitions and the complexity obligation

An ordinary prime is a prime other than 2 and 5. Write the positive balance
as

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p, \tag{E}
\]

where $a,e\ge1$ and $P$ is a finite set of ordinary primes. Every ordinary
prime on the left has valuation exactly one, since its valuation on the
right is either zero or one. It has exactly one supplier among the two
sources and the rows $p+1$. Each row therefore has the exact factorization

\[
p+1=2^{h_p}5^{w_p}\prod_{r\in C(p)}r,
\qquad h_p\ge1,\quad w_p\ge0. \tag{1}
\]

Each child is smaller than its parent. Thus the rows form the two disjoint
complete source forests $D_2(a)$ and $D_5(e)$. Define

\[
L(P)=\#\{p\in P:C(p)=\varnothing\},
\qquad
J(P)=\#\{p\in P:C(p)\ne\varnothing, 2^{h_p}5^{w_p}\ne2\}.
\tag{2}
\]

These are the exact counts in the saved live R2 source, blob
`f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`. Leaves are excluded from $J$.
A branching row whose smooth multiplier is 2 is also excluded from $J$.
The theorem `ForestCore.bounded_complexity` supplies an exponent bound
conditional on uniform bounds for $L$ and $J$. Neither bound follows
from merely having finitely many source packets.

The inherited transfer parameters are

\[
X=c+\sum_{p\in D_2}w_p=e-\sum_{p\in D_5}w_p,
\qquad c=v_5(2^a+1),\qquad
Y=\sum_{p\in D_5}h_p=\lfloor X\log_2 5\rfloor.
\tag{3}
\]

The branch under investigation permits $X\to\infty$. No bounded-edit
assumption is available on arbitrary pairs from that branch. In particular,
the previous balanced-endpoint theorem with a fixed edit budget cannot be
invoked to infer a uniform $X$ bound.

## 3. An exact source-valuation criterion

### Proposition 1

Let $\beta\in\{2,5\}$, $n\ge1$, and let $p\notin\{2,5\}$ be a prime
dividing $\beta^n+1$. Then

\[
\boxed{v_p(\beta^n+1)
=v_p(\beta^{p-1}-1)+v_p(n).} \tag{4}
\]

Consequently $v_p(\beta^n+1)=1$ if and only if both

\[
p\nmid n,\qquad \beta^{p-1}\not\equiv1\pmod {p^2}. \tag{5}
\]

The second condition is precisely non-Wieferichness for base $\beta$.
No assertion about the density or infinitude of such primes is needed.

**Proof.** Let the order of $\beta$ modulo $p$ be $2d$. Since
$\beta^n=-1\pmod p$, $d\mid n$, $t=n/d$ is odd, and
$\beta^d=-1\pmod p$. Also $2d\mid p-1$, so $p\nmid d$. The elementary
odd-prime lifting identity gives

\[
v_p(\beta^n+1)=v_p(\beta^d+1)+v_p(t)
=v_p(\beta^d+1)+v_p(n). \tag{6}
\]

For completeness, the lifting identity follows by writing an exponent as
an integer coprime to $p$ times a power of $p$. Factoring $z^u-1$ shows
no valuation change when $p\nmid u$, while the binomial expansion of
$(1+p^k v)^p-1$, $p\nmid v$, raises the valuation by exactly one.
Apply this to $z=-\beta^d\equiv1\pmod p$ and the odd exponent $t$.

Now write $p-1=2d k$. Since $k<p$, $p\nmid k$. Hence

\[
v_p(\beta^{p-1}-1)
=v_p(\beta^{2d}-1)
=v_p(\beta^d+1), \tag{7}
\]

because $p\nmid\beta^d-1$. Equations (6) and (7) prove (4). The first
term of (4) is at least one, so valuation one is equivalent to (5).
$\square$

### Corollary 1

Let

\[
Q_2=(2^a+1)/5^{v_5(2^a+1)},\qquad Q_5=(5^e+1)/2.
\]

In every positive (E),

\[
\gcd(a,Q_2)=\gcd(e,Q_5)=1, \tag{8}
\]

and every prime divisor of $Q_2$, respectively $Q_5$, is non-Wieferich
for base 2, respectively 5. Conversely, for either of these ordinary source
parts, coprimality with its source exponent together with non-Wieferichness
of every prime factor is equivalent to its being squarefree.

The converse concerns source squarefreeness only. It does not imply
admissibility of descendant rows, disjointness of the two forests, or (E).
The division by 2 in $Q_5$ is exact because $5^e+1\equiv2\pmod4$.

This identifies a concrete missing hypothesis in a proposed use of local
prime constructions. The existing local-root-witness proof explicitly does
not assert $v_p(2^a+1)=1$ universally; its finite examples do verify it.
Replacing that stated limitation by a universal assertion would require
additional input. Even adding (5) would leave the complete ordinary-supply
and cross-source compatibility conditions unproved.

## 4. What happens for a single growing prime in the five exponent

### Proposition 2

For every prime $q>18013$, the exponent $e=4q$ satisfies **all literal
five-exponent filters** in the assigned H2. Its source decomposes as

\[
5^{4q}+1=626\,C_q,\qquad
C_q=\Phi_{8q}(5)=\frac{625^q+1}{626}. \tag{9}
\]

Moreover

\[
\gcd(C_q,626q)=1,\qquad
\operatorname{ord}_p(5)=8q
\quad\text{for every prime }p\mid C_q. \tag{10}
\]

In particular every such $p$ is an ordinary prime with $p\equiv1\pmod{8q}$.
The complete ordinary source part $313C_q$ is squarefree if and only if
every prime factor of $C_q$ is non-Wieferich for base 5.

**Proof of the filters.** The odd-$e$ implication is vacuous, $8\nmid4q$,
and $e\ge41$. If $e\bmod2d=d$ for one of the listed $5\le d\le38$,
then $d\mid4q$. Since $q>d$ is prime, this would imply $d\mid4$,
impossible. None of $11497,18013,11071$ divides $4q$: each is odd,
strictly between 1 and $q$, and so cannot divide the prime $q$.

**Proof of the source claims.** Since $q$ is odd, the quotient in (9)
is the integer polynomial

\[
C_q=625^{q-1}-625^{q-2}+\cdots-625+1.
\]

Evaluation modulo 626 gives $C_q\equiv q\pmod{626}$, proving
$\gcd(C_q,626)=1$. Fermat's congruence $625^q\equiv625\pmod q$, together
with $q\nmid626$, gives $C_q\equiv1\pmod q$. Also $C_q$ is odd and
$C_q\equiv1\pmod5$.

If $p\mid C_q$, its order divides $8q$ and does not divide $4q$.
For odd prime $q$, the only possibilities are $8$ and $8q$. Order 8
would imply $p\mid5^4+1=626$, already excluded. This proves (10).

Thus no prime factor of $C_q$ divides $4q$. The fixed root 313 also
does not divide $4q$, and its valuation in the source is exactly one,
by (9) and $\gcd(C_q,626)=1$. Applying Proposition 1 to the remaining
roots proves the final equivalence. $\square$

There are arbitrarily large primes $q>18013$, so the literal filters do
not bound this family of exponents. This is **not** a construction of
admissible source forests or actual H2 integers. Even source squarefreeness
for arbitrary $q$ was not proved here.

### Exact residual forest requirements

For any actual (E) with $e=4q$, each nonbase five-root $p\mid C_q$ has
$p\equiv1\pmod8$, so $h_p=1$. Put

\[
J_p=\prod_{r\in C(p)}r.
\]

Its row must satisfy the simultaneous conditions

\[
p+1=2\cdot5^{w_p}J_p,\qquad
5^{w_p}J_p\equiv1\pmod{4q}. \tag{11}
\]

All $J_p$ must be squarefree ordinary products, their factors must have
complete descending closures, and these closures must be pairwise
disjoint and disjoint from the binary source forest. These are necessary
conditions on **all** roots, not conditions on one selected primitive
root. A bound on the number of cyclotomic packets gives no bound on their
prime factors, the descendant branches, or the internal exceptional rows.

For this family the odd part of $e$ has 

\[
\tau(e_{\mathrm{odd}})=2,\qquad \omega(e_{\mathrm{odd}})=1. \tag{12}
\]

Thus even the inherited bound
$\tau(e_{\mathrm{odd}})=O_\varepsilon(\log(X+2)^{2+\varepsilon})$
does not contradict $q\to\infty$ when $X\to\infty$. The two packets
in (9) do not give $L\le2$: one packet may contain many distinct roots,
and one root may have many descendant leaves. Nor do they bound $J$.
Even a single internal chain can contain many non-two multipliers.
This explains the remaining logical gap in this route without asserting
that any escaping actual family exists.

## 5. A precise finite-root-probe limitation

The following elementary statement concerns a specific class of finite
tests. It does not concern all finite proofs or all arithmetic algorithms.

### Proposition 3

Fix any finite set $S$ of ordinary primes. For $p\in S$, record only

\[
t_p(e)=\min\{2,v_p(5^e+1)\}\in\{0,1,2\}. \tag{13}
\]

There are infinitely many $e\ge41$ satisfying every literal H2
five-exponent filter and

\[
t_p(e)=t_p(4)\quad\text{for every }p\in S. \tag{14}
\]

One may also include the complete successor closures of every root
detected in the fixed set $S$. These detected-root closures remain identical
to the ones at $e=4$. Additional source roots outside $S$ and their closures
are not included in this data.

**Proof.** Enlarge $S$, if necessary, to contain $313,157,79$. Let
$\mathcal D$ be the exact finite set of $d$'s in H2 and set

\[
T=\operatorname{lcm}\!\left(
8, \{2d:d\in\mathcal D\},
11497,18013,11071,
\{p(p-1):p\in S\}\right). \tag{15}
\]

For every integer $k\ge1$, put $e_k=4+kT$. This is 4 modulo 8,
4 modulo each $2d$, and 4 modulo each of the three excluded odd
divisors. Since every $d\ge5$, all required congruence exclusions hold.
The odd-$e$ condition is again vacuous, and $e_k\ge41$.

Euler's congruence modulo $p^2$ gives
$5^{p(p-1)}\equiv1\pmod {p^2}$. Therefore

\[
5^{e_k}+1\equiv5^4+1=626\pmod {p^2}, \tag{16}
\]

which proves (14). The only ordinary root detected at $e=4$ is 313,
and its complete closure is

\[
5^4+1=2\cdot313,\quad
313+1=2\cdot157,\quad
157+1=2\cdot79,\quad
79+1=2^4\cdot5. \tag{17}
\]

Thus it has distinct ordinary labels, squarefree ordinary supply, and no
collision. The following are all remainders for trial division by primes
at most the respective square roots:

| Label | Trial divisors | Corresponding remainders |
|---:|---|---|
| 313 | 2, 3, 5, 7, 11, 13, 17 | 1, 1, 3, 5, 5, 1, 7 |
| 157 | 2, 3, 5, 7, 11 | 1, 1, 2, 3, 3 |
| 79 | 2, 3, 5, 7 | 1, 1, 4, 2 |

Every remainder is nonzero, proving these labels prime. Every other fixed
prime in $S$ remains absent as a source root by (16). Hence the detected-root
closure data are identical. $\square$

An exclusion based solely on a violation in these fixed-root data cannot
eliminate every exponent $e_k$. This conclusion permits a genuine
five-source initialization and the exact H2 exponent filters, unlike a
construction made only from relaxed integer labels. Nevertheless, it
does **not** imply that any full $D_5(e_k)$ exists: primes outside $S$
can be new roots, can occur to higher multiplicity, and can force
descendants colliding with the fixed component. A moving-prime argument,
a uniform structural theorem, or a cross-source contradiction can use
exactly that additional information. No obstruction to such arguments is
claimed. Proposition 3 also does not assert that any $e_k$ has the form
$4q$ with $q$ prime; Sections 4 and 5 are separate statements.

## 6. What was checked, and what remains unproved

The exact target and the actual R2 definitions were read again. The local
root-witness proof was checked specifically for its source-valuation
limitation. The saved ledger was searched for prior source-order,
terminal-root, child-product, leaf-packing, and finite-screen results.
Several proposed intermediate observations were already present there
and are not counted as new results here:

- Even five-source roots have $v_2(p+1)=1$.
- Primitive-order packets and lower bounds for child-product mass do not
  themselves bound the full forest.
- Existing divisor-packing bounds already allow arbitrary numbers and
  sizes of roots; their small divisor-count consequence leaves prime
  exponent values unrestricted.
- The older finite-sieve-limit report constructs relaxed infinite forests
  avoiding finite screens. Proposition 3 is instead a finite-data statement
  about the actual source $5^e+1$; neither statement constructs (E).

Propositions 1–3 are fully proved above with elementary arithmetic. No
probabilistic primality assertion, factorization of $5^{4q}+1$, density
theorem, or numerical search limit is used in them. Formula (17) is the
complete finite arithmetic certificate needed by Proposition 3. No new
Lean kernel check is claimed, and no actual H2 solution or counterexample
was produced. The finite root examples reviewed in the older proof do not
verify a universal non-Wieferich assertion.

To close the unbounded-$X$ route, an additional theorem must exclude the
simultaneous exact source/descendant/cross-source conditions, or derive an
absolute bound from them. This work supplies neither an upper bound on the
child-product mass nor a uniform bound on $L$ or $J$. The prime-exponent
case is an explicit remaining test case for that missing theorem; it is
not asserted to be the only remaining configuration. The bounded-$X$,
fixed-$e$ obligation also remains outside this continuation.

## Source map

1. **Exact target:** saved `TARGET_H2.txt`, blob
   `b9ea54b770ec502f2dc5884bfa3e4178546b9985`, reproduced in the parent report.
2. **Live R2 reduction:** local `assigned_h2_live_R2.lean`, blob
   `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`; definitions of the actual leaf
   and internal non-two counts, and `ForestCore.bounded_complexity`, read
   directly. Its upstream proof is an inherited result, not a new local
   kernel verification.
3. **Local root construction:**
   [local-root-witness-obstruction proof](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/local-root-witness-obstruction-20261207/PROOF.md),
   blob `c4af04e521e49cf000ccd115cedfb714db48851e`; available local primary
   copy read for the exact distinction between local roots and actual (E).
4. **Inherited divisor count:**
   [logarithmic-divisor-packing](https://github.com/miracleyacchi-lab/open-math-research/blob/b17ce9e303d43b0cc033e72d4161f1644ed9e4c3/Erdos1052/Reports/logarithmic-divisor-packing-20261205/PROOF.md),
   blob `bfbd2bc5b8075a094da64aea486106327502bf3b`; stated consequence read
   in the saved ledger, not independently reproved in this continuation.
5. **Earlier finite-screen comparison:**
   [finite-sieve-limit](https://github.com/miracleyacchi-lab/open-math-research/blob/19ae969ce3c5ddca87a7c1156bf173ab6dd4dfb7/Erdos1052/Reports/finite-sieve-limit-20261206/PROOF.md),
   blob `071ea927a9c51c9ef15cc65152ecc1c55f46a191`; its scope was compared
   using the saved ledger entry, not a new proof of its analytic claims.
6. **Previous child continuation:** local `assigned_h2_unbounded.md`, blob
   `0a59b4e7c62a0b19ea48de90acdfdace0d118555`; fixed-edit balanced-endpoint
   theorem and explicit limitations. No fixed edit bound is supplied here.

No remote repository write or official proof submission was performed by
this child agent.
