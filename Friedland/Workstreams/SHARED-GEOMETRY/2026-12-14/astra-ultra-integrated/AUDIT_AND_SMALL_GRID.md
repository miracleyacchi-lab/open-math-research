# Friedland 5.1: a smaller exact witness grid and a status audit

**2026-12-14 · Paper result, not a Lean submission.** The new argument below is a general bridge from an existing complex tangent witness to the literal bounded factors. It does **not** establish that a witness exists in every format. The proof works at arbitrary rank, not just at the conjectured ceiling. No novelty claim relative to the entire interpolation literature is needed.

## 1. The two levels of the question

Put $A=\mathbb C^a,B=\mathbb C^b,C=\mathbb C^c$, $3\le a\le b\le c$, $N=abc$, $r_*=\lceil N/(a+b+c-2)\rceil$. For vectors $x_t,y_t,z_t$ write
\[
 U_t=A\otimes y_t\otimes z_t+x_t\otimes B\otimes z_t+x_t\otimes y_t\otimes C,\qquad
 L=\sum_{t=1}^r U_t .
\]
This is the Jacobian image of the sum-of-simple-tensors map, including at tuples with some zero factors.

[Friedland, Conjecture 5.1, p. 12](https://arxiv.org/pdf/0805.3777#page=12) asks for generic complex rank $r_*$ when $c\le(a-1)(b-1)$, excluding $(3,2p+1,2p+1)$. The lower bound follows from $\dim U_t\le a+b+c-2$ and the characteristic-zero Jacobian dimension criterion. Conversely a full Jacobian of the sum map at $r_*$ implies dominance, hence a dense open subset of its image by constructibility; the smaller-rank closure is proper. Thus **full span at the ceiling** suffices. Proving all lesser secants have expected dimension is not required.

The [registered root](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical) asks for generic rank. Many children instead require $\exists x,y,z$ with integer entries in $[0,2N]$, **then** $\forall T\,\exists u,v,w$ expressing $T$ in the three tangent arms. This quantifier order is precisely $L=A\otimes B\otimes C$ at fixed factors. The following removes a large degree loss in passing to that grid.

## 2. Homogeneous interpolation on the nonnegative grid

**Lemma.** If $m\ge2$, $S=\{0,1,\ldots,m-1\}$, and a homogeneous complex polynomial $F$ of degree $d\le 2m-2$ vanishes on $S^n$, then $F=0$.

**Proof.** Let $P(X)=\prod_{s\in S}(X-s)$. Divide successively by the monic $P(X_i)$ to write
\[
 F=\sum_i P(X_i)G_i+R,\qquad \deg G_i\le d-m,\qquad \deg_{X_i}R<m\quad\text{for all }i.
\]
Indeed cancelling a term with exponent at least $m$ subtracts a multiple with no larger total degree and lowers that variable's exponent. Previously reduced variables remain reduced. The grid values force $R=0$ by the one-variable root bound applied successively.

If some $G_i$ is nonzero, take $s$ maximal among degrees in the **other** variables of monomials of all $G_i$, measuring each relative to its own index $i$. Then $s\le d-m\le m-2$. For an attaining index $i$ choose an off-$i$ monomial $V$ of degree $s$ with nonzero univariate coefficient $g(X_i)$ in $G_i$. In $P(X_i)g(X_i)$ any power $X_i^k$ with $k>s$ contributes to $X_i^k V$ without cancellation from $P(X_j)G_j$ for $j\ne i$: there $X_i$ is an off-$j$ variable, of degree at most $s$. Homogeneity therefore permits only $k=d-s$ above $s$. The constant term is zero. Thus $P(X_i)g(X_i)$ is nonzero, with powers drawn from
\[
 \{1,\ldots,s\}\cup\{d-s\}.
\]
It vanishes at all $m-1$ positive nodes. But a nonzero polynomial with at most $s+1$ terms has at most $s$ distinct positive roots: take a nonzero real or imaginary part, divide out the lowest power, differentiate, and use Rolle's theorem inductively. This contradicts $m-1>s$. Hence all $G_i$ vanish. $\square$

The positivity and characteristic-zero argument are intentional. The assertion is not being applied to an arbitrary finite field.

## 3. The small-grid rank theorem

**Theorem.** For any number of points $r$ and any fixed subspace $W\subseteq A\otimes B\otimes C$, a complex tuple with $\dim(W+L)\ge k$ exists if and only if one exists with entries respectively in the following integer alphabets:
\[
 x:\ 0\le x_i<\lceil(b+c)/2\rceil,\quad
 y:\ 0\le y_j<\lceil(a+c)/2\rceil,\quad
 z:\ 0\le z_k<\lceil(a+b)/2\rceil .
\]
All three may in particular use the common alphabet of size $\lceil(b+c)/2\rceil$. In a square format $a\times m\times m$ it has size $m$.

**Proof.** Change one vector at a time. For $x=x_t$ freeze all other vectors (including $y=y_t,z=z_t$), and pass to the quotient by
\[
 W_0=W+\sum_{s\ne t} U_s + A\otimes y\otimes z .
\]
The remaining columns are the images of $x\otimes M$, with $M=B\otimes z+y\otimes C$. If $y,z\ne0$, $\dim M=b+c-1$ and $x\otimes(y\otimes z)$ already maps to zero for **every** $x$. Consequently the rank in this quotient is at most $b+c-2$. If one complementary vector vanishes the bound also holds, since the dimension of $M$ is at most $\max(b,c)$ and both dimensions are at least two.

Let $d$ be the current quotient rank. If $d=0$ choose any nonzero grid vector. Otherwise in fixed bases the quotient map $M\to (A\otimes B\otimes C)/W_0$, $v\mapsto[x\otimes v]$, has a $d$-minor nonzero at the current $x$. Its entries are linear homogeneous in $x$, so this minor is homogeneous of degree $d\le b+c-2\le 2\lceil(b+c)/2\rceil-2$. By §2 it is nonzero somewhere on the indicated grid. This replacement does not decrease the total rank, since $W_0$ is fixed during the step. Repeat cyclically for every vector. A new quotient and minor may be chosen at each step; no simultaneous choice of a pivot or gauge is assumed. The reverse implication is inclusion of the grid in $\mathbb C$. $\square$

**Consequences.**

* Taking $W=0,k=N,r=r_*$ gives the literal bounded-factor conclusion wherever complex spanning has been proved: the alphabets embed in $\{0,\ldots,2N\}$. All replacements are made before $T$ is chosen. No scalar-height or rationality assumption is imposed on the initial construction.
* For a **finite family** of rank lower bounds on sums $W_j+\sum_{t\in I_j}U_t$, with common factors and fixed $W_j,I_j$, the same argument preserves all of them simultaneously. At a step multiply the chosen nonzero minors for the conditions using $t$ (use $1$ for rank zero). Their product is homogeneous and nonzero at the current vector. If $q_t$ tests use $t$, an alphabet of size $\max(2,\,1+\lceil q_t(b+c-2)/2\rceil)$ suffices for $x_t$, cyclically for $y_t,z_t$. This only preserves previously attained ranks; it does not license replacing a coupled condition by separately chosen, incompatible witnesses.
* The theorem also applies to the maximum rank below full span. It does **not** force the dimension count to be attained. Nor does it by itself preserve auxiliary nonlinear equations, coordinate identifications between different slots, or a prescribed support pattern.

## 4. A finite-prime consequence, with an explicit lifting direction

Set $M=\lceil(b+c)/2\rceil-1$. In the full-span case with $W=0$ an integral Jacobian minor of order $N$ provided by §3 has a nonzero determinant $D_0$. Each entry has absolute value at most $M^2$, and each column has support of size at most $bc$. Hadamard gives
\[
 1\le D_0^2\le (bc\,M^4)^N .
\]
For **any** set of distinct primes with squared product exceeding this bound, complex spanning is therefore equivalent to full row rank on the same integer grid modulo at least one prime in the set. Necessity follows because the product cannot divide $D_0$; sufficiency follows by lifting a nonzero minor. This is an exact format-by-format criterion, not a feasibility claim for searching those grids. A lone modular success always suffices; a lone failure at a small prime does not disprove complex spanning.

## 5. Audit of the active route (14 December 2026, UTC)

The scope is the public [research snapshot](https://github.com/miracleyacchi-lab/open-math-research/tree/c28688c4fda76a511a6a9ca0c0234a12ebfac2b2/Friedland). Against its untruncated Git tree, 9,318/9,318 file paths containing “friedland” case-insensitively were matched to their Git blob SHA-1 in the archive and scanned, including 2,075 Markdown and 444 Lean files under Friedland and 3,091 Lean files under ResearchVerification. This establishes byte coverage at the pin, **not** independent proof review of all those files or of every other branch. For current routing use [Workstreams](https://github.com/miracleyacchi-lab/open-math-research/tree/c28688c4fda76a511a6a9ca0c0234a12ebfac2b2/Friedland/Workstreams) rather than treating a historical ledger entry as a checker verdict.

The official base ID is **Arxiv.0805.3777.isGenericRank_of_le_critical**. At [upstream 3ebe82fb](https://github.com/lefttosolve2/open-math-agents/tree/3ebe82fb626669af723c415457da375741c46507/reductions) the square, rectangular, and further rectangular-H3 reduction files have respective Git blob IDs 9db47a73a371230a4a82175a6afa8d45ca6c8ddc, e14cfa345c4ce68b585750a8d302e50e45d18b4e, a88dc90e53ef1060432e0bfbd14bb67958d4af51. The first two match the research target registry. Use the following **one sufficient route**; alternatives are not extra mandatory hypotheses.

1. Root R1.H1 (five-slice squares) is marked proved. At R1.H2 use R2 to split into strict-interior squares and rectangles. In the square R1, the $7\times8\times8$ child is marked proved. Its sibling was reduced in [merged #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348), not proved there.
2. [SQUARE-H1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H1) is **all** $7\times m\times m$, $m\ge7$. [PR #227367](https://github.com/lefttosolve2/open-math-agents/pull/227367) was open, not merged. Its 25 reductions and 73 proofs include a reported standalone H1 theorem and a proposed four-way H2 reduction. The author explicitly distinguishes local and static checks from official ancestor and exact registered-target checking. No proof of the four proposed H2 children is claimed.
3. [SQUARE-H2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2) is $3\le a\le m$, $m<(a-1)(m-1)$, $a\notin\{5,6,7\}$, excluding odd three-slice squares. The [exact unconditional source endpoint](https://github.com/miracleyacchi-lab/open-math-research/blob/c28688c4fda76a511a6a9ca0c0234a12ebfac2b2/ResearchVerification/Friedland/SquareH2/CompleteSquareH2.lean) applies SmallOddFinalOne.exact_of_torus to TorusAnchor13_258.square. The existence of that line is not a kernel or upstream verdict. The [Dec 13 tracking issue](https://github.com/miracleyacchi-lab/open-math-research/issues/2) was a different snapshot. The separate [Dec 14 A/B probe](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49283551427) covers an ancestor, not this theorem.
4. In the rectangular R1 the $3\times4\times5$ modular child is marked proved. [RECT-H2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2) remains the unsplit $3\times b\times c$, $5\le b<c<2(b-1)$: [#184372](https://github.com/lefttosolve2/open-math-agents/pull/184372) was open. The pinned [exact_of_remaining_gates](https://github.com/miracleyacchi-lab/open-math-research/blob/c28688c4fda76a511a6a9ca0c0234a12ebfac2b2/ResearchVerification/Friedland/RectH2/DenseSupportWitness.lean) is conditional: it takes (i) the nonadjacent cases outside $26b<15r_*$ and $4r_*<7b$ not handled by DirectSimpleCase, and (ii) an unbalanced NarrowChart witness. These are premises of **that formal route**, not an assertion that no paper argument exists. The [focused Hall check](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49194958628) explicitly is not the full route.
5. [RECT-H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3) **has** been reduced by [merged #186426](https://github.com/lefttosolve2/open-math-agents/pull/186426). Its H1 ($5,m,m+1$) is proved. Its [remaining H2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.H2) is $4\le a\le b<c<(a-1)(b-1)$ excluding $(4,b,b+1),(5,b,b+1),(4,2k,2k+2),(6,2k,2k+4)$. The reduction itself treats three of the four families. Do not conflate this child with RECT-H2.

The [original paper, §5](https://arxiv.org/pdf/0805.3777#page=12) records the equality boundary and the $3\times 2p\times 2p$, $4\times m\times m$ cases. [Abo–Ottaviani–Peterson](https://arxiv.org/abs/math/0607191) give genuine specialization and partial-secant techniques, not a blanket assertion that every split has expected dimension. [Buczyński–Michałek](https://arxiv.org/abs/2611.34052) concerns asymptotic maximal rank, not the exact generic ceiling. These comparisons are targeted, not an exhaustive bibliography.

## Appendix. All registered reductions seen from the root

Recursive inspection of the public Left to Solve child listings reached 25 pages with descendants, 37 reductions and 88 different hypothesis IDs: 40 marked proved and 48 marked open step. **Not a progress percentage**: alternative reductions overlap in mathematical scope. The table omits the common base ID; states are in H1, H2, … order, P = proved, O = open step. Each row links to its parent. The PR column reports the linked source, not an independent CI check of every row.

| Reduction suffix | Linked source | Children |
|---|---|---|
| [.R3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical#reductions) | [#18795](https://github.com/lefttosolve2/open-math-agents/pull/18795) | P O O |
| [.R2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical#reductions) | [#6570](https://github.com/lefttosolve2/open-math-agents/pull/6570) | P O O P |
| [.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical#reductions) | [#3300](https://github.com/lefttosolve2/open-math-agents/pull/3300) | P O |
| [.R3.H2.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H2#reductions) | [#130198](https://github.com/lefttosolve2/open-math-agents/pull/130198) | P P O |
| [.R3.H3.R2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H3#reductions) | Lean file | O O |
| [.R3.H3.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H3#reductions) | [#168847](https://github.com/lefttosolve2/open-math-agents/pull/168847) | P O |
| [.R2.H1.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R2.H1#reductions) | [#31265](https://github.com/lefttosolve2/open-math-agents/pull/31265) | P P |
| [.R1.H2.R3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2#reductions) | [#179001](https://github.com/lefttosolve2/open-math-agents/pull/179001) | P O |
| [.R1.H2.R2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2#reductions) | [#8525](https://github.com/lefttosolve2/open-math-agents/pull/8525) | O O |
| [.R1.H2.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2#reductions) | [#6443](https://github.com/lefttosolve2/open-math-agents/pull/6443) | P O O |
| [.R1.H2.R3.H2.R2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R3.H2#reductions) | [#219326](https://github.com/lefttosolve2/open-math-agents/pull/219326) | P O |
| [.R1.H2.R3.H2.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R3.H2#reductions) | [#200367](https://github.com/lefttosolve2/open-math-agents/pull/200367) | P O |
| [.R1.H2.R2.H1.R2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1#reductions) | [#184401](https://github.com/lefttosolve2/open-math-agents/pull/184401) | P O |
| [.R1.H2.R2.H1.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1#reductions) | [#27027](https://github.com/lefttosolve2/open-math-agents/pull/27027) | P O |
| [.R1.H2.R2.H2.R2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2#reductions) | [#179734](https://github.com/lefttosolve2/open-math-agents/pull/179734) | O O |
| [.R1.H2.R2.H2.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2#reductions) | [#17733](https://github.com/lefttosolve2/open-math-agents/pull/17733) | P O O |
| [.R1.H2.R1.H2.R3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2#reductions) | [#186099](https://github.com/lefttosolve2/open-math-agents/pull/186099) | P O |
| [.R1.H2.R1.H2.R2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2#reductions) | [#22061](https://github.com/lefttosolve2/open-math-agents/pull/22061) | P O |
| [.R1.H2.R1.H2.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2#reductions) | [#20987](https://github.com/lefttosolve2/open-math-agents/pull/20987) | P O |
| [.R1.H2.R1.H3.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3#reductions) | [#7820](https://github.com/lefttosolve2/open-math-agents/pull/7820) | O O |
| [.R1.H2.R2.H1.R1.H2.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2#reductions) | [#169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) | O O |
| [.R1.H2.R2.H2.R1.H3.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3#reductions) | [#186426](https://github.com/lefttosolve2/open-math-agents/pull/186426) | P O |
| [.R1.H2.R1.H2.R2.H1.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1#reductions) | [#36794](https://github.com/lefttosolve2/open-math-agents/pull/36794) | P P P P |
| [.R1.H2.R1.H3.R1.H1.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H1#reductions) | [#9817](https://github.com/lefttosolve2/open-math-agents/pull/9817) | P O |
| [.R1.H2.R1.H3.R1.H2.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2#reductions) | [#12200](https://github.com/lefttosolve2/open-math-agents/pull/12200) | P O |
| [.R1.H2.R1.H3.R1.H1.R1.H2.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H1.R1.H2#reductions) | [#14831](https://github.com/lefttosolve2/open-math-agents/pull/14831) | P P P O |
| [.R1.H2.R1.H3.R1.H2.R1.H1.R2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H1#reductions) | [#22377](https://github.com/lefttosolve2/open-math-agents/pull/22377) | P P |
| [.R1.H2.R1.H3.R1.H2.R1.H1.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H1#reductions) | [#17105](https://github.com/lefttosolve2/open-math-agents/pull/17105) | P P O |
| [.R1.H2.R1.H3.R1.H2.R1.H2.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H2#reductions) | [#17918](https://github.com/lefttosolve2/open-math-agents/pull/17918) | O O |
| [.R1.H2.R1.H3.R1.H2.R1.H2.R2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H2#reductions) | [#23031](https://github.com/lefttosolve2/open-math-agents/pull/23031) | P P O O |
| [.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4#reductions) | [#34270](https://github.com/lefttosolve2/open-math-agents/pull/34270) | O O |
| [.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2#reductions) | [#37191](https://github.com/lefttosolve2/open-math-agents/pull/37191) | P P P |
| [.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3#reductions) | [#276862](https://github.com/lefttosolve2/open-math-agents/pull/276862) | O O |
| [.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2#reductions) | [#90330](https://github.com/lefttosolve2/open-math-agents/pull/90330) | O O |
| [.R1.H2.R1.H3.R1.H2.R1.H2.R2.H1.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H2.R2.H1#reductions) | [#36897](https://github.com/lefttosolve2/open-math-agents/pull/36897) | P P |
| [.R1.H2.R1.H3.R1.H2.R1.H2.R2.H4.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H2.R2.H4#reductions) | [#41491](https://github.com/lefttosolve2/open-math-agents/pull/41491) | O O |
| [.R1.H2.R1.H3.R1.H2.R1.H2.R2.H4.R1.H1.R1](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H2.R2.H4.R1.H1#reductions) | Lean file | O O |
