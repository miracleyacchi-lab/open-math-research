# Marked forest norms, uniform concentration bounds, and an exact aggregation ceiling

2026-12-08 JST. Status **M/C/O**: a paper proof and exact finite regression
checks; the original H2 remains **OPEN**. No new Lean or official-checker
acceptance is claimed.

The literal target is
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.
The exact declaration, blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`, is
copied without change in [TARGET_H2.txt](TARGET_H2.txt). Both parities of the
five exponent and every original congruence filter are retained.

This continuation audits the proposed next step of summing the previous
cyclotomic local bounds. It proves an explicit ceiling for that particular
scalar aggregation and refines the constants in a forest coefficient estimate.
The earlier CONCENTRATION report already proved a forest-size-independent
(L+O(r)) bound, with error $r\log2+2r$. The present direct induction gives
the precise factor $2^{r-\ell}3^\ell$. Independence from unselected forest
size is therefore a retained earlier principle, not a new discovery.
Section 4 checks the interface with adjacent-cluster rank; its concentration
corollary is weaker than earlier results and is not counted as new progress.

## 1. Exact setting and conventions

Let a positive integer have the form

\[
N_0=2^a5^e\prod_{p\in P}p,
\qquad a,e\ge1,
\]

where $P$ consists of distinct primes other than 2 and 5, and assume

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

An ordinary prime has valuation one on the right. It consequently occurs
in exactly one factor on the left, with multiplicity one. Join $p$ to each
ordinary prime dividing (p+1). These children are smaller than $p$, and
each child has a unique supplier. The finite ordinary graph is therefore a
rooted forest, with roots supplied by one of the two source factors. Its
two source forests are disjoint. Selecting whole factors of a source and
taking their complete ordinary closures preserves this disjointness.

Fix an orientation $(\beta,\gamma)=(2,5)$ or ((5,2)). In a selected complete
source forest $S$, write

\[
p_v+1=\beta^{h_v}\gamma^{w_v}
          \prod_{u\in\operatorname{Ch}(v)}p_u,
\quad
Q=C\prod_{v\in\operatorname{Roots}(S)}p_v,
\quad C=\gamma^c.
\]

The original row multiplier is at least 2 and each label is at least 3.
For the five-source orientation, every $w_v\ge1$, whereas $h_v$ may be zero.
Let

\[
H=\sum_{v\in S}h_v,
\quad W=c+\sum_{v\in S}w_v,
\quad F(S)=\prod_{v\in S}\frac{p_v+1}{p_v}.
\]

Cancellation of the internal ordinary factors gives the exact identity

\[
QF(S)=\beta^H\gamma^W. \tag{1}
\]

Choose some row occurrences and replace their own-base factors
$\beta^{h_v}$ by formal variables. Unless grouping is explicitly stated,
different selected rows use independent variables. All other own-base
factors and all cross factors stay numeric. Define recursively

\[
f_v=(\text{retained row factor})
    (\text{selected variable, if present})\prod_{u\in\operatorname{Ch}(v)}f_u-1,
\quad \mathcal P=C\prod_{v\in\operatorname{Roots}(S)}f_v.
\]

At the actual variable values, $\mathcal P=Q$. The coefficient norm is
$\|f\|_1=\sum_\alpha|c_\alpha|$, after combining equal monomials.

Let $r$ be the number of selected **occurrences**, $\ell$ the number of
selected leaves with $w_v=0$, and $H_0$ the sum of unselected own heights.
Set

\[
K=2^{r-\ell}3^\ell,
\qquad T=\beta^{H_0}\gamma^W. \tag{2}
\]

The cross charge $W$, number of vertices, depth, and branching are
unrestricted throughout these statements.

## 2. A coefficient norm independent of the unselected vertex count

**Theorem 1.** With the definitions above,

\[
\boxed{\|\mathcal P\|_1\le KT.} \tag{3}
\]

If the forest is nonempty, the stronger upper bound (KT-C) holds. For the
five-source orientation $\ell=0$, so the factor is exactly $2^r$.
No source equation or primality is needed for this coefficient lemma: it
holds for any finite forest with original multipliers at least 2 and actual
positive labels at least 3.

### Proof

For a subtree rooted at $v$, let $T_v$ be the product of all retained
numeric row factors. Assign a cost 3 to each selected pure leaf, a cost 2
to every other selected row, and a cost 1 to every unselected row. Let

\[
K_v=\prod_{u\text{ in the subtree}}\text{cost}(u).
\]

We prove the stronger induction invariant

\[
\|f_v\|_1+1\le K_vT_v. \tag{4}
\]

An unselected leaf has $f_v=M-1$ and $T_v=M\ge2$, so (4) is equality.
For an unselected internal vertex, put $A_i=K_iT_i$ for its children.
Each child polynomial is nonzero, since its actual evaluation is positive;
hence $A_i\ge2$. Submultiplicativity gives

\[
\|M\prod_i f_i-1\|_1+1
\le M\prod_i(A_i-1)+2
\le M\prod_i A_i.
\]

The last step uses $M\ge2$ and
$\prod_iA_i-\prod_i(A_i-1)\ge1$.

At a selected vertex write its retained factor as $D=\gamma^{w_v}\ge1$.
Multiplication by a variable preserves the coefficient norm, including
when the same variable occurs in descendants. Thus

\[
\|Dx\prod_i f_i-1\|_1+1\le D\prod_i A_i+2.
\]

For an internal vertex $D\prod_iA_i\ge2$, so a factor 2 absorbs the last
two units. For a leaf with $D\ge2$, $\|Dx-1\|_1+1=D+2\le2D$.
The only remaining case is a pure selected leaf, where
$\|x-1\|_1+1=3$. This proves (4).

Multiplying the root inequalities and using
$\prod_i(A_i-1)\le\prod_iA_i-1$ for a nonempty root family gives
$\|\mathcal P\|_1\le KT-C$. The empty forest has $\mathcal P=C$ and
satisfies the nonstrict version of (3). This proves the theorem.

Shared variables are allowed. If $k$ groups have sizes $g_1,\ldots,g_k$,
then $r=\sum_i g_i$ in (2), and the degree in group variable $i$ is at
most $g_i$. Grouping is permitted for the rank application when all actual
own heights within a group coincide.

### Sharpness and comparison with the earlier norm

The constant 3 for a pure selected leaf cannot be replaced by a smaller
universal constant in this general integer-forest statement. A leaf

\[
f_0=x-1
\]

followed by $j$ unselected multiplier-2 rows gives

\[
f_j=2^j x-(2^{j+1}-1),
\qquad \|f_j\|_1=3\cdot2^j-1,
\qquad T_j=2^j.
\]

These are integer controls, not asserted arbitrarily long genuine prime paths.

The previous generic coefficient estimate was $2^{|S|}T$. Both bounds
remain available, so their minimum may be used. The new bound is especially
useful with a small selected set and a large unselected forest. It is not
uniformly numerically smaller: many selected pure leaves can make $K$
larger than $2^{|S|}$. The primary regression explicitly records such cases.

## 3. Connection to the active-factor rank theorem

Suppose the actual source factor has a representation

\[
Q=\prod_{j\in I}(1+\beta^{e_j})^{\lambda_j}, \tag{5}
\]

where the $e_j$ are distinct positive integers and the nonzero integers
$\lambda_j$ are combined multiplicities. Let $A\subseteq I$ be the active
source indices. Freeze the others. Define

\[
M=\sum_{j\in I}|\lambda_j|,
\qquad F_0=\sum_{j\notin A}|\lambda_j|e_j,
\qquad D=k+|A|\ge1,
\]

where $k$ is the number of selected vertex groups. Use the integer
polynomial obtained by moving the negative binomial factors to the side
containing $\mathcal P$. Its norm is strictly below $\beta^J$ for

\[
\boxed{
J=H_0+F_0+
\left\lceil\log_\beta(K\,2^M\gamma^W)\right\rceil+2.
} \tag{6}
\]

Indeed its norm is at most
(2^M\beta^{F_0}(\|\mathcal P\|_1+1)
\le2^{M+1}K\beta^{H_0+F_0}\gamma^W<\beta^J).

**Theorem 2.** Every selected group height and every active source exponent
is at most

\[
\boxed{
D^{D/2}J\left(\prod_{i=1}^k g_i\right)
             \left(\prod_{j\in A}|\lambda_j|\right).
} \tag{7}
\]

This is the previous rank theorem with (6) replacing its vertex-count
coefficient cost. In binary independent marks, the old convenient estimate
contained $2H_0$; (6) contains only one $H_0$, together with the explicit
cost of selected occurrences.

### Rank proof, including the exact hypotheses

At the actual tuple, each nonzero monomial has the value
$c_\alpha\beta^{\alpha\cdot u}$, with integral nonnegative exponent.
Sort these exponents and partition between consecutive exponents whose
gap is at least $J$. Each cluster sums to zero separately: the first
cluster's absolute sum is smaller than $\beta^{L+J}$, where $L$ is its
last exponent, while all later terms are divisible by that power. Remove
the zero cluster and repeat.

Rows formed from adjacent exponent-vector differences within each cluster
have integer right sides in ([0,J)). Suppose their matrix has a nonzero
rational kernel. Clear denominators and deform variable $i$ by

\[
v_i(t)=v_i(1)t^{s_i},\qquad t>0.
\]

Every cluster stays identically zero. If a selected forest row changes,
choose a deepest changing row and reverse all slopes if necessary. That
row is $B t^s-1$, with $B>1,s>0$, and has a zero in ((0,1)).
At the parent, the value is -1 when that child is zero and is positive at

$t=1$. Continuity propagates a positive zero to a true root. The product
$\mathcal P$ is then zero, while every positive-real binomial on the
opposite side of (5) is positive, a contradiction.

If only source variables change, one would have a constant Laurent product
$\prod_j(1+\beta^{e_j}t^{s_j})^{\lambda_j}$. Choose a nonzero slope of
maximal absolute value $q$. The corresponding nonzero root with angle
$\pi/q$ and radius $\beta^{-e_j/s_j}$ can be canceled only by a factor
whose absolute slope is an odd multiple of $q$. Maximality makes it $q$.
Equal radius then forces the same slope sign and the same positive $e_j$.
Distinct combined exponents in (5) exclude cancellation from the opposite
side. Negative slopes cause only Laurent monomials and do not affect this
nonzero-root argument. Thus the matrix has full column rank $D$.

Choose $D$ independent rows. Its determinant is a nonzero integer. Entries
in group column $i$ have absolute value at most $g_i$, and entries in
source column $j$ at most $|\lambda_j|$. Cramer's rule and Hadamard's
column estimate prove (7). The bound for the replaced column can be omitted
if a sharper single-coordinate bound is desired.

If all $e_j=m s_j$, one source variable $z=\beta^m$ suffices. Its degree
can be arbitrarily large. Solving for $m$ replaces that entire column, so

\[
m\le(k+1)^{(k+1)/2}J\prod_i g_i, \tag{8}
\]

with $F_0=0$ in (6), independently of the degree of the source polynomial.
The factor-count cost $M$ is still present in (8); Section 5 removes it
for the separate one-mark primitive statement.

## 4. Rank-interface check: a weaker rederivation of prior concentration

Now let $S$ be a **full** source forest, $Q=\beta^n+1$, in (E), and
select $r\ge1$ independent rows. Let

\[
S_r=\sum_{v\text{ selected}}h_v,
\quad C_r=(r+1)^{(r+1)/2},
\quad \kappa_{\beta,r,\ell}=\lceil\log_\beta(2K)\rceil+1.
\]

**Theorem 3.** For every such selection,

\[
\boxed{
S_r\le\left(1-\frac1{C_r}\right)n+\kappa_{\beta,r,\ell}.
} \tag{9}
\]

This applies to all exponents, both source bases, all values of $W$, and
arbitrary branching/depth. It makes no comparison between two solutions.

### Proof

Use the full-source relation $\mathcal P-y-1=0$. Since $r\ge1$, the
forest is nonempty and $KT\ge2$. Theorem 1 gives

\[
\|\mathcal P-y-1\|_1\le KT+1<2KT.
\]

Thus the rank proof works with the smaller integer

\[
J_{\rm full}=H_0+\lceil\log_\beta(K\gamma^W)\rceil+1
            =\lceil\log_\beta(KT)\rceil+1,
\]

and yields $n\le C_rJ_{\rm full}$.

The complementary source and its forest contribute a factor strictly
larger than 1 to the abundance identity (E). Consequently

\[
(1+\beta^{-n})F(S)<2.
\]

By (1), the exact relation with the selected charge is

\[
T\beta^{S_r}=(\beta^n+1)F(S)<2\beta^n. \tag{10}
\]

Taking an integer ceiling in $KT<2K\beta^{n-S_r}$ gives

\[
J_{\rm full}\le n-S_r+\lceil\log_\beta(2K)\rceil+1.
\]

Combining with $n\le C_rJ_{\rm full}$ proves (9). The cross charge has
disappeared through the exact identity, not through an assumed bound.

For any two binary-source rows, $K\le9$, so

\[
\boxed{h_i+h_j\le\left(1-\frac1{3\sqrt3}\right)a+6.} \tag{11}
\]

For any two five-source rows, $K=4$, so

\[
\boxed{h_i+h_j\le\left(1-\frac1{3\sqrt3}\right)e+3.} \tag{12}
\]

In (12), $h_v=v_5(p_v+1)$, in accordance with the chosen orientation.
The coefficient is approximately 0.807550. One may choose the two largest
own heights. These are interface checks, not improved concentration results.
The earlier SELF_DISPERSION report already proves, on either full source,
$S_r\le(1-2^{-r})(n+\log_\beta(64r))$, and sharper individual half-row
bounds. More strongly, Section 5 of signed-truncation-frontier proves for
all five-source positive charges, sorted decreasingly,
$W_k+w_k\le e$ and $W_k\le(1-2^{-k})e$, at every rank and in both
parities. Later cumulative-cuts refinements are retained as well.
Those earlier bounds must be used whenever they are stronger.
The two-row determinant refinement considered during review would not
change this historical assessment and is not presented as a new result.

Neither (9) nor its proof bounds $r$ or the total number of rows. Charge
distributed among an unbounded number of vertices is still permitted by
these inequalities.

## 5. One-mark primitive common scale without a factor-count cost

Let $Q=\Phi_{2R}(\beta^m)$, where $m\ge1$ is an integer and $R\ge3$
is odd and squarefree, and
assume its complete ordinary forest is nonempty. Select one row of own
height $h$. With the remaining resource $T=\beta^{H_0}\gamma^W$, its
source polynomial is affine:

\[
\mathcal P(x)=Ax-B,
\qquad 1\le A\le T,
\qquad 1\le B<2T. \tag{13}
\]

To see this, follow the selected vertex to its root. Every ancestor is an
affine operation $z\mapsto qz-1$, where its fixed multiplier times its
off-path child labels is an integer $q\ge2$. The slope is a product of
these coefficients, off-path roots, and the retained factor at the selected
row. Each off-path root product is at most its smooth row budget by (1),
so $A\le T$. The intercept is a suffix-product geometric sum along this
path, times the fixed outside roots and direct factor, and is strictly
smaller than twice the corresponding product. This proves $B<2T$.

Since a cyclotomic polynomial has constant term 1 here,

\[
Q\equiv1\pmod{\beta^m},
\qquad
\beta^{\min(h,m)}\mid B+1,
\qquad \beta^{\min(h,m)}\le2T. \tag{14}
\]

Put $x=\beta^m$. The Möbius product shows

\[
\frac{Q}{x^{\varphi(R)}}
=\prod_{t\mid R}(1+x^{-R/t})^{\mu(t)}>
\exp\left(-\frac{x}{x^2-1}\right)>\frac12.
\]

Indeed the denominator exponents are distinct positive odd integers, whose
inverse-power sum is at most $x/(x^2-1)\le2/3<\log2$. Since
$\varphi(R)\ge2$, it follows that $Q>\beta^{2m}/2$.

If $h\ge m$, (14) already gives $\beta^m\le2T$. If $h<m$, then

\[
\frac{\beta^{2m}}2<Q<A\beta^h\le T\beta^{m-1},
\]

so $T>\beta^{m+1}/2\ge\beta^m$. Therefore

\[
\boxed{m\le H_0+W\log_\beta\gamma+\log_\beta2.} \tag{15}
\]

There is no vertex-count, radical-count, or Möbius-factor-count term in
(15). Its conclusion concerns $m=n/R$, not the primitive index $n$.

The hypothesis $R\ge3$ matters. For $R=1$, a safe general conclusion is
$\beta^m\le2T^2$, together with (14). The ordinary source 3 at base 2,

$m=1,h=2,T=1$, attains equality in the square bound. More directly within
(E), the known example $(a,e)=(6,1)$ has binary source 65 and forest
$13\to7$, with direct factor 5. Marking the row at 7 gives $h=3,H_0=1,W=1$
and $T=10$. The invalid extension of (15) would assert $64\le20$.
This genuine control is outside H2 because $e=1<41$.

## 6. Why the proposed scalar packet sum cannot overrun the budget

The full independent proof is [AGGREGATION.md](AGGREGATION.md). We give its
central argument here because it changes the next research step.

Write a host exponent as $n_{\rm host}=bu$, with $b$ a power of 2 and

$u$ odd. The primitive factors are indexed by $d\mid u$, with

\[
n_d=bd,\quad R_d=\operatorname{rad}(d),\quad
\deg\Phi_{2bd}=b\varphi(d),\quad
\sum_{d\mid u}b\varphi(d)=n_{\rm host}. \tag{16}
\]

For one such radical $R$, choose ANY active subset
$\mathcal T\subseteq\{t:t\mid R\}$ containing $1$. It need not be
closed under divisors. The factor corresponding to $t$ has exponent
$n_d/t$, and $1\in\mathcal T$ means the top exponent is active.
Choose $r\ge0$ independent forest rows and put

\[
C(t)=t^{t/2},\quad k=|\mathcal T|\ge1,\quad D=r+k,
\qquad
\alpha=\frac1{C(D)}-\sum_{\substack{t\mid R\\t\notin\mathcal T}}\frac1t.
\]

The local rank lower bound has index contribution $n_d\alpha$.
For the previous special choice $\mathcal T=\{t:t\mid R_0\}$, the
frozen sum is exactly
$\prod_{q\mid R}(1+1/q)-\prod_{q\mid R_0}(1+1/q)$.
The theorem below is stronger: it covers every active subset containing the
top exponent, including all non-core choices.

**Theorem 4.** For every odd squarefree radical, every such active subset,
and every $r\ge0$,

\[
\boxed{\max(\alpha,0)\le
 \frac{\varphi(R)}{R\,C(r+1)}.} \tag{17}
\]

### Proof

Let $U$ be the prime divisors $q$ of $R$ for which the divisor
$q$ itself belongs to $\mathcal T$. Write

\[
j=|U|\le k-1,\quad
y_0=\prod_{q\in U}(1-1/q),\quad
z=\prod_{\substack{q\mid R\\q\notin U}}(1-1/q),\quad
\sigma=\sum_{\substack{q\mid R\\q\notin U}}1/q.
\]

Every missing prime divisor is itself a distinct omitted divisor term, so
the frozen sum in $\alpha$ is at least $\sigma$. Because all these
primes are odd, $y_0\ge(2/3)^j\ge2^{-(k-1)}$. For every integer
$i\ge1$,

\[
\left(\frac{C(i+1)}{C(i)}\right)^2
=(i+1)(1+1/i)^i\ge4.
\]

Consequently $C(r+k)/C(r+1)\ge2^{k-1}$, and therefore

\[
\frac1{C(r+k)}\le\frac{y_0}{C(r+1)}.
\]

The elementary product inequality $1-z\le\sigma$, together with
$0<y_0/C(r+1)\le1$, now gives

\[
\begin{aligned}
\alpha
&\le\frac{y_0}{C(r+1)}-\sigma\\
&\le\frac{y_0}{C(r+1)}(1-(1-z))
=\frac{y_0z}{C(r+1)}
=\frac{\varphi(R)}{R\,C(r+1)}.
\end{aligned}
\]

The right side is positive, so the same bound applies to the positive
part of $\alpha$. Replacing $C(D)$ by its ceiling in the original
rank bound only decreases $\alpha$. An additional grouped-mark degree
product also only decreases that index coefficient.

If every selected packet uses at least $r_{\min}$ rows, (16)-(17) give

\[
\boxed{
\sum_{d\text{ selected}}n_d\max(\alpha_d,0)
\le\frac{n_{\rm host}}{C(r_{\min}+1)}.
} \tag{18}
\]

Active subsets and numbers of marks may vary from packet to packet. In
particular, at least one selected row per packet makes the right side

$n_{\rm host}/2$.

In contrast, the full weighted source resource is exactly

\[
H+W\log_\beta\gamma
=\log_\beta(\beta^{n_{\rm host}}+1)+\log_\beta F(S)
>n_{\rm host}. \tag{19}
\]

Thus these scalar index contributions cannot themselves exceed the full
resource. They constrain how much can be removed by selected large rows;
to turn that into a contradiction requires additional information about
the **actual distribution** of the resource. This theorem does not prove
all combinations of the rank inequalities with other arithmetic facts
ineffective, and it is not a counterexample to H2.

The ceiling is sharp as a statement about the coefficients: $R=R_0=1,r=1$
gives (1/2). Excluding that base packet, $R=q\to\infty,R_0=1,r=1$ gives

\[
\frac{\alpha}{\varphi(q)/q}=\frac{q-2}{2(q-1)}\longrightarrow\frac12.
\]

These are coefficient examples, not assertions of realizable H2 solutions.

Finally the common scales in (15) obey

\[
\sum_{d\mid u}\frac{bd}{\operatorname{rad}(d)}
=b\prod_{q^j\parallel u}\left(1+\frac{q^j-1}{q-1}\right),
\]

\[
\boxed{
\sum_{\substack{d\mid u\\d>1}}\frac{bd}{\operatorname{rad}(d)}
\le\frac{n_{\rm host}-b}{2}.
} \tag{20}
\]

This follows from $\varphi(\operatorname{rad}(d))\ge2$ for $d>1$.
Consequently plain summation of the improved one-mark bound (15) also
does not finish H2. Multiplying by $\varphi(\operatorname{rad}(d))$ restores
the degree but multiplies the local resource by the same unbounded factor;
disjointness does not justify dropping that weight.

## 7. Verification and remaining obligations

The exact scripts and their separate outputs are in this directory. The
primary checker exercises the new norm and the inherited rank argument
together, using integer coefficient dictionaries and rational matrix rank.
The independent norm checker imports no primary implementation and includes
arbitrary branching, grouped variables, long unselected paths, and the sharp
pure-leaf family. The separate budget checker uses only exact rational
arithmetic. Every final script was run twice with byte-identical output.

The three genuine exact-(E) controls are $(a,e)=(2,1),(6,1),(18,4)$. All lie
outside H2. Locally admissible source factors and positive integer trees
are not presented as new unitary perfect numbers. There are zero H2
witnesses. The finite checks supplement the displayed proofs; they do not
establish their universal quantifiers by extrapolation.

The original source coefficient estimate remains valid and can be combined
with the new one by taking the minimum. No existing record is deleted or
silently promoted to kernel verification. No new Lean executable was
available locally, and no active Lean module or official submission was
changed.

The unresolved issue is still a uniform absolute bound on $a$ for every
literal H2 instance. We have not bounded the number of vertices, the number
of leaves, the residual own heights, the radical of either exponent, or
the transfer $X$. A divergent family with charge spread across growing
forests is not ruled out by the present results. No completion percentage
is inferred.

## 8. Source audit

See [SOURCES.md](SOURCES.md) for immutable primary reports, the earlier stronger concentration bounds, the retained external-literature audit, and exact boundaries on what was freshly checked.
