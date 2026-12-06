# Unbounded transfer in H2: exact integration audit and remaining arithmetic gap

## Status and scope

**No uniform upper bound on $X$, $e$, or $a$ is proved here. H2 remains open.** This note audits the unbounded-$X$ alternative without restricting the parity of $e$, the number of ordinary primes, the depth of a source forest, or its branching. It gives an exact reduction of the two-hub determinant information and a precise scalar obstruction to closing the argument from budgets alone. The scalar profiles below are **not unitary perfect numbers, ordinary-admissible complete source forests, or counterexamples to H2**.

Repository snapshot: `ec566b34c935bbeb849c31239d39ec2ebd814e8f`; ledger blob supplied by the parent: `50fb6310d79bb45d52343f191b468270f1f96022`. The unchanged H2 declaration has source blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`. It requires $e\ge41$ and says *if $e$ is odd*, then $e\equiv1\pmod6$; it does not assume that $e$ is odd.

Read scope: the eight primary local proofs listed in §7 were read in full for this audit. The recovered global exclusion of 41 was also read in full, and its tail-covering argument was independently checked. The pure-cap and zero-charge results were reviewed in the preceding continuation and their immutable current blobs were checked again. This is not a claim to have rerun every historical computation or reproved the whole archive.

## 1. Exact identities, with the source charges kept distinct

For positive integers $a,e$ and a finite set $P$ of distinct odd primes different from 5, the balance is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Ordinary-prime supply is unique. The two source descendant forests $D_2,D_5$ are disjoint and complete, and their union is $P$. Write each ordinary row as

\[
p+1=2^{h_p}5^{w_p}\prod_{q\text{ child of }p}q,
\qquad h_p\ge1,\quad w_p\ge0.
\]

Put

\[
X=v_5(2^a+1)+\sum_{D_2}w_p,\qquad
Y=\sum_{D_5}h_p.
\]

Cancellation of the ordinary labels, separately in the two complete forests, gives

\[
\sum_{D_2}h_p=a-Y,\qquad
\sum_{D_5}w_p=e-X, \tag{1}
\]

\[
(1+2^{-a})F(D_2)=\frac{5^X}{2^Y}=T,\qquad
(1+5^{-e})F(D_5)=\frac2T, \tag{2}
\]

where $F(S)=\prod_{p\in S}(1+1/p)$. Thus

\[
1<T<2,\quad Y=\lfloor X\log_2 5\rfloor,\quad
F(P)=\frac2{(1+2^{-a})(1+5^{-e})}. \tag{3}
\]

In particular $X\le e$, $Y\le a$, and $X\to\infty$ forces both $a,e\to\infty$ and $F(P)\to2$. These identities hold for both parities of $e$. They do not bound $X$.

The distinction between own charge and transferred charge matters. A lower bound on $a-Y$ is a lower bound on the binary source's retained dyadic charge. The corresponding five-source deficit is $e-\sum_{D_5}w_p=X$. Neither lower bound is an upper bound on $X$.

## 2. Exact reduction of the hub determinant

The two-hub supply matrix, with rows indexed by source $2,5$ and columns by supplied prime $2,5$, is

\[
M=\begin{pmatrix}a-Y&X\\Y+1&e-X\end{pmatrix}.
\]

The extra 1 is $v_2(5^e+1)=1$, valid for every positive $e$. Its column sums are $a+1,e$. Consequently the hub Laplacian is

\[
L=\operatorname{diag}(a+1,e)-M
=\begin{pmatrix}Y+1&-X\\-(Y+1)&X\end{pmatrix}. \tag{4}
\]

For the only nonempty odd-hub set, namely $\{5\}$, its principal determinant is $X$, its complementary coefficient is $Y+1$, and the strict interval from the general hub-minor theorem is exactly

\[
5^X<2^{Y+1}<2\,5^X. \tag{5}
\]

This is equivalent to $2^Y<5^X<2^{Y+1}$, hence to the floor condition in (3). There is no second odd hub to supply another principal-minor interval. The two log surpluses are

\[
s_2=X\log5-Y\log2,\qquad
s_5=(Y+1)\log2-X\log5,
\]

and satisfy $s_2,s_5>0$, $s_2+s_5=\log2$. Thus **the general determinant theorem, when specialized to H2, supplies the same one phase interval already present in exact E**. Treating it as a further independent restriction would count the same information twice. This statement is an algebraic specialization of [S2], not a new global exponent theorem.

## 3. Scalar profiles with unbounded $X$

### 3.1 Budgets and abundance alone

For any integer $X\ge1$, let $Y=\lfloor\log_2(5^X)\rfloor$. Choose integers $a\ge Y+1$, $e\ge X+1$, and define the formal positive quantities

\[
F_2^*=\frac{5^X}{2^Y(1+2^{-a})},\qquad
F_5^*=\frac{2^{Y+1}}{5^X(1+5^{-e})}. \tag{6}
\]

They satisfy $1<F_i^*<2$, all identities (1)–(5) at the scalar level, and the exact product in (3). To verify strict lower bounds, use the integer gaps

\[
5^X-2^Y\ge1,\qquad 2^{Y+1}-5^X\ge1.
\]

For example $T-1\ge2^{-Y}>2^{-a}$, so $F_2^*>1$; similarly $2/T-1\ge5^{-X}>5^{-e}$. The matrix entries $a-Y,X,Y+1,e-X$ are positive integers. Taking $a,e\to\infty$ gives $F_2^*F_5^*\to2$.

This proves that the scalar identities, positivity, determinant intervals, and the limit $F(P)\to2$, taken by themselves, cannot imply an absolute $X$ bound. **The numbers $F_i^*$ have not been represented as the abundance products of prime forests.**

### 3.2 Literal H2 exponent filters and finite direct-source tests can coexist with these profiles

Take the known exact-E control $(a_0,e_0)=(18,4)$. Its disjoint source forests are

\[
C_2=\{3,7,11,13,19,37,109\},\qquad
C_5=\{79,157,313\}.
\]

The binary roots are $13,37,109$, since $2^{18}+1=5\cdot13\cdot37\cdot109$; the five root is 313, since $5^4+1=2\cdot313$. Their complete row products are

\[
F(C_2)=\frac{102400}{52429},\qquad
F(C_5)=\frac{320}{313},\qquad
F(C_2)F(C_5)=\frac{32768000}{16410277}<2. \tag{7}
\]

The gap is $52554/16410277>0$. The independent check verifies every row, unique ordinary supply, primality of these labels by trial division, and the exact integer E identity. This control is outside H2 because $e_0=4<41$.

Let $\mathcal Q$ be **any fixed finite set of ordinary primes**. Choose a fixed period $L\ge3$ divisible by:

- 36, 8, 20, 6, 10 and 14;
- every (2d) appearing in H2's finite $e$-residue list;
- 11497, 18013 and 11071;
- $\operatorname{ord}_{q^2}(2)$ and $\operatorname{ord}_{q^2}(5)$ for every $q\in\mathcal Q$.

For each $X\ge1$, set

\[
a_X=18+LX,\qquad e_X=4+LX. \tag{8}
\]

Then $a_X/18$ and $e_X/4$ are odd positive integers, so both old source factors divide the new sources. All the literal exponent congruence filters in the saved H2 declaration hold: they agree with $a_0=18,e_0=4$ modulo the relevant periods, $v_2(a_X)=1$, $v_2(e_X)=2$, and $e_X\ge41$. The odd-$e$ premise is vacuous here, as it must be for an allowed even-$e$ branch. Moreover

\[
a_X\equiv18\pmod{20},\qquad
v_5(2^{a_X}+1)=1,
\]

the latter by $a_X=2s$ with $s\equiv9\pmod{10}$ and LTE. Thus the recovered necessary restriction $v_5(2^a+1)\le1$ is also respected.

For every $q\in\mathcal Q$, the new sources have exactly the same residues modulo $q^2$ as the old sources. This preserves any fixed collection of direct-source divisibility tests and valuations truncated at 2. Arbitrarily high fixed precision can equally be imposed by replacing $q^2$ with $q^k$. It is a finite-congruence construction, not an assertion that the complete new sources are ordinary-admissible.

With $\mathcal Q=C_2\cup C_5\cup\{41\}$, the independent check uses

\[
L=3696158828709766160266227000180442560.
\]

In particular each old source-root multiplicity remains exactly 1 and each old internal vertex remains absent from both direct sources, as in the control. The original known core itself is disjoint and legal. New factors, new descendants, and collisions involving them are not certified.

### 3.3 Even the two fixed core abundance inequalities can be met for unbounded $X$

The interval

\[
I=\left(\frac{102400}{52429},\frac{313}{160}\right)\subset(1,2)
\]

is nonempty by (7). The number $\alpha=\log_2 5$ is irrational: a rational equality would imply $5^u=2^v$ for positive integers $u,v$. Therefore the fractional parts of $X\alpha$ are dense in $[0,1]$, and infinitely many $X$ satisfy $T_X=2^{\{X\alpha\}}\in I$.

For completeness, density follows from the pigeonhole principle: for every $\varepsilon>0$, some positive integer $q$ has $0<\|q\alpha\|<\varepsilon$. The successive multiples of this small positive or negative circle step form an $\varepsilon$-net. Translating this finite net by any tail point shows that every tail of the sequence meets every open interval. Hence the hits are unbounded, not just nonempty.

For these $X$, the large exponents in (8) ensure

\[
F_2^*>F(C_2),\qquad F_5^*>F(C_5). \tag{9}
\]

This can also be proved without limiting notation. The first positive rational gap $T_X-F(C_2)$ is at least $1/(52429\,2^Y)$, whereas $F(C_2)2^{-a}=102400/(52429\,2^a)$. Thus $a-Y\ge17$, since $2^{17}>102400$, is sufficient. Similarly $e-X\ge4$, since $5^4>320$, suffices for the second inequality. Both hold in (8).

The exact finite check finds $X=3,149,792,1435$ in $1\le X\le2048$. The infinitude assertion comes from the proof just given, not from this finite list.

**Scope of the obstruction.** These profiles satisfy all scalar supply budgets, the exact phase interval, all literal H2 exponent filters, an arbitrary prescribed finite set of direct-source congruences consistent with the control, the old core divisibilities, and both old core abundance lower bounds. They do not satisfy a verified complete prime support for E. In particular ordinary supply at previously unexamined primes and below new large source roots remains wholly open. This is the explicit place where a new global argument must enter.

## 4. Why the existing bounds do not yet close the unbounded-transfer branch

| Input already available | What it rigorously controls | Missing step for an absolute upper bound |
|---|---|---|
| Exact two-source cancellation, disjointness, and hub minors | Integer budgets and the phase interval $1<T<2$ | A restriction on which such phases and budgets can be realized by complete prime forests |
| Own-valuation half bounds and arbitrary-depth square-root gaps [S5–S6] | A single own charge cannot approach half the source exponent too closely; ancestors and side factors are also charged | No uniform bound on the number of charged vertices or a summable global deficit when many charges are small |
| Cross-transfer/Yu bounds [S3] | For a collision-free binary source, retained dyadic charge grows at least on the order of $\log a/\log\log a$; stronger bounds hold at fixed charged count | This is a lower bound on retained cost. Both the cost and the charged count may increase |
| Five-source width inequality [S7] | With deficit $d=X$, positive-return count $r\ge1$ and maximum antichain size $L$, $e\le(3d+1)(1+r/L)^L$; fixed width gives a growing lower bound on $d$ | Neither $r$ nor $L$ is uniformly bounded; allowing $X\to\infty$ meets rather than contradicts the conclusion |
| Uniform pure-forest cap $C_*<2$ [S9] | A wholly pure forest cannot supply abundance approaching 2 | Mixed vertices are allowed, and their number and charges are not uniformly bounded |
| Uniform smooth-leaf tail and bounded low frontier witnesses [S10] | A definite abundance deficit forces bounded actual prime labels and complete descendant trees | Bounded repeated descendants need not have bounded or shared true source roots; the same low subtree may occur below successively larger roots |
| Stable-source-core extraction [S4] | Every hypothetical divergent family has controlled finite/infinite stable-core alternatives | Infinite stable cores are compatible with unbounded accumulated charge; finite cores can leave a positive residual abundance requiring repeated bounded descendants |
| Zsigmondy packet counts and zero-charge quotient rigidity [S11] | New divisor layers need distinct primitive roots and, often, positive five charge | The available charge $X$ is unbounded; a growing prime index has small divisor multiplicity but unbounded size |
| Matveev, S-unit signatures, and fixed-core/fixed-description packing [S8, S12] | Finiteness or quantitative packing for fixed charge, a fixed number of vertices, or a fixed comparison core | No uniform bound on the description size, charge, or pattern coefficients; those hypotheses cannot be silently dropped |

For example, the valid pointwise inequalities $2w_p+1\le e$, or $e-2w_p\gg\sqrt{(e-w_p)/\log(2e)}$, do not imply $\sum w_p\le e-Ce$. Summing them also sums a copy of the source exponent for every vertex, so the resulting inequality grows with the uncontrolled vertex count. Likewise a theorem forcing more mixed vertices is a complexity lower bound, not a cap on $X$.

The least-repeated-prime arguments in the joint-budget report whose force comes from a parameter $R\to\infty$ cannot be used here with that conclusion: H2 fixes the repeated odd prime at $R=5$.

The stable-core alternatives are important. If one source has infinitely many stable divisor packets, their associated positive charges can tend to infinity along with $X$. If both source cores are finite, the residual abundance product is strictly greater than 1; the bounded-frontier theorem then forces repeated low descendants in one or both colors. Neither conclusion makes their true source ancestors finite. Replacing “shared descendant” by “shared true source root” would be an unsupported strengthening.

The new zero-charge quotient theorem is stronger than the old path-only result, but its strength is a bound on consecutive *zero-cost* extensions or on their number at a fixed baseline. A long chain with positive charge, or a sequence of large prime indices incomparable under divisibility, is not excluded by that theorem alone.

## 5. Recovered exclusion of 41

The old global-followup proof [S13] proves the first assertion for $a\ge6,e\ge3$. The original exact certificate replay has now passed. The boundary cases extend its consequence to **every exact E with positive $a,e$**:

\[
41\notin P,\qquad a\not\equiv10\pmod{20},\qquad v_5(2^a+1)\le1. \tag{10}
\]

Its infinite-tail covering is valid: if 41 occurs, it is the unique vertex congruent to 2 modulo 3 and locks the parents of 3 and 7. Every large vertex lies on the unique ancestor chain of a small prefix root or of a large terminal smooth leaf. Summing those chains is an upper bound even when several choices overlap. A terminal large leaf has $h+w$ odd. With the certified 27 candidates, at most seven small prefix roots, and the stated exact smooth tail, the displayed upper bound is

\[
\frac{24739011624960000000000}{12735338267079923890027}
<\frac{1600}{819}=R(6,3).
\]

Here is the full boundary argument. If 41 occurs, its closure contains 3 and 7, whose three row dyadic charges are $1+2+3=6$. The total ordinary dyadic charge equals $a$, so necessarily $a\ge6$. If $e=1$, the source $5^e+1=6$ already supplies 3, contradicting the supply of 3 by 41. If $e=2$, the source $5^e+1=26$ forces 13, and the rows of 13 and 41 both supply 7. These cases are impossible. All remaining $e\ge3$ fall under the old theorem. Finally, $v_5(2^a+1)\ge2$ would give $a=10u$ with $u$ odd, hence $41\mid2^{10}+1\mid2^a+1$, which is excluded.

This child independently reviewed the logical tail coverage; it did not duplicate the historical-audit agent's successful original verifier execution. This result must be retained as prior, with the elementary boundary extension made explicit. In particular the earlier isolated path/source exponent 2,173,610, although locally legal in the limited probe, **cannot be completed to E for any positive $e$**. Calling that exponent globally unresolved would omit an existing obstruction.

Restriction (10) cuts a genuine branch, but it bounds only the direct source contribution $v_5(2^a+1)$. It leaves the sum $\sum_{D_2}w_p$ in $X$ unbounded. Section 3 deliberately respects the direct valuation restriction, while making no assertion about absence of 41 from an unknown full support.

## 6. What remains to be proved

A successful all-H2 argument needs a statement using the **full prime factorization and unique ordinary supply** that cannot be reduced to the scalar conditions above. Examples of sufficient missing conclusions would be:

1. A uniform $X$ bound for all exact E in the target, together with the separate outstanding control of $a$ at bounded $X$; or
2. A direct contradiction to every $a\to\infty$ exact-E family, including its finite-core and infinite-core alternatives; or
3. A uniform bound on a finite description that is strong enough to make the existing S-unit or signature finiteness results apply globally.

None of these is established by the present integration. A uniform count of low anchors, a bound on the number of prime factors of an exponent, or a lower bound on the work forced below a source root is not a substitute for any of them. The scalar construction does not prove the full problem impossible to solve by those methods; it proves only that the particular aggregate equations require further arithmetic input.

## 7. Provenance and exact checks

All repository links below are pinned to the audited main. The source manifest records the corresponding Git blob hashes and read scopes.

- **S1.** [Joint budgets](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/joint-budgets-20261204/README.md), blob `57bb68901ebe8d7fd15443a6c09aaa65b3d67426`.
- **S2.** [Hub minors](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/joint-budgets-20261204/HUB_MINORS.md), blob `8c7d8053689a9e486eeca34d02f03df7977b63ef`.
- **S3.** [Cross transfer](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/joint-budgets-20261204/CROSS_TRANSFER.md), blob `182f61fd2912551230831680aaa671b46d931952`.
- **S4.** [Stable source cores](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/stable-source-cores-20261205/PROOF.md), blob `be7e7f6585e43989c027c27a02ad9328917d2ec1`.
- **S5.** [Ancestor bounds](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/joint-budgets-20261204/ANCESTOR_BOUND.md), blob `9119cc1014d2491671975b8766205a5573dc05f6`.
- **S6.** [Arbitrary-depth gaps](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/joint-budgets-20261204/ARBITRARY_DEPTH_GAP.md), blob `d9c898f5981608b6331a84e421e1ad720971d6f1`.
- **S7.** [Width versus deficit](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/joint-budgets-20261204/WIDTH.md), blob `d89cd6b511f10b902413155e63b58c8a1439d606`.
- **S8.** [Unit signatures](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/unit-signature-20261206/PROOF.md), blob `60d9e018085f382bfc786acbb4c5e9150e0e8834`.
- **S9.** [Recovered pure-prefix cap](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Research/2026-12-02/Recovered/pure_prefix_cap/README.md), blob `aa84276ba5dacbca801cf18a24fae43f4bd25230`; $C_*=1180591620717411303424/600933325557896522919<2$.
- **S10.** [Shared frontiers and uniform tails](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/shared-frontier-ray-gap-20261205/PROOF.md), previously read blob `79cbb39d346803f074777d37a10275bf7c46b122`.
- **S11.** [Zero-charge quotient rigidity](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/zero-charge-quotient-rigidity-20261207/PROOF.md), current blob `1688297e2e37cb7c242ff30cb8b10e3c79ff975f`.
- **S12.** [Auxiliary-prime local charge](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Reports/auxiliary-prime-local-charge-20261205/PROOF.md), previously read blob `b51ac23e6467218860d30ed24e61c018350188e3`; fixed-charge logarithmic estimates are conditional in exactly that parameter.
- **S13.** [Global exclusion of 41](https://github.com/miracleyacchi-lab/open-math-research/blob/ec566b34c935bbeb849c31239d39ec2ebd814e8f/Erdos1052/Research/undated/global-followup/erdos1052_global_followup_proof.md), blob `44ede3b6859dab5d38731eff84aac547d54fc6b7`.

Independent program: `completion_unbounded_x_check.py`, standard library only, no imports from the parent audit. Execute `python -I -S completion_unbounded_x_check.py > completion_unbounded_x_check.json`.

Executed controls: one complete known exact-E support, 288 direct rational scalar profiles, 2,048 formal exponent/budget/filter profiles, 45,056 modular source checks modulo the squares of 11 fixed primes, and four nonempty core-phase hits. The program never constructs $2^{a_X}+1$ or $5^{e_X}+1$ as gigantic integers and performs no full factorization at the formal exponents. The count of constructed H2 E-supports is zero. No Lean/kernel check or official submission was performed.
