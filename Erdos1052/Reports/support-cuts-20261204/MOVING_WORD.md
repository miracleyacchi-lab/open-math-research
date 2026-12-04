# A positive cost outside a repeated unary word on a moving forest

Let an exact `H2` forest contain $K$ disjoint occurrences of one and the same unary multiplier word, each ending at a genuine ordinary child of label at least 3. A word may be above a fork that has further occurrences below it. Cutting out the $K$ words leaves the ordinary residual rows. At least one occurrence must belong to each source. The underlying forest, the positions of the occurrences, the word, every residual charge, the number of residual vertices, and the direct charge $b_0=v_5(2^a+1)$ may all vary. The copies here are disjoint sets of rows, although their paths to the source can overlap. Different words with the same aggregate affine map and charges are equally admissible.

Write $H,W$ for the total dyadic and five-adic charge of **one** word, $L=H\log2+W\log5$ and
\[
 E=b_0\log5+\sum_{v\;\mathrm{residual}}(h_v\log2+w_v\log5).
\]
Any fixed subtree or large externally specified tip must be expanded and its complete residual charges included in this definition. Put $N_K=(2K^2+1)^2$. For every sequence with fixed $K$ and $L\to\infty$,
\[
 \boxed{\displaystyle\liminf\frac E L\ge
   \frac1{4K^2(N_K+1)+2}.}                                              \tag{1}
\]
The constant is deliberately conservative. This is a restriction on the fraction of the total budget which can be carried by boundedly many copies of a single affine word in a *varying* forest. For example, in a putative divergent sequence, a fixed number of synchronized words cannot carry all but a vanishing fraction of the budget, even when the number of residual rows tends to infinity. No periodicity of the individual letters is assumed. There is no computable onset asserted from this proof.

## Uniform height bound for elimination

Put $x=2^H,y=5^W,M=xy$. A collapsed word sends a child $z$ to $Mz-u$, with the same $0\le u<M$ at all occurrences. A residual row with multiplier $t_v=2^{h_v}5^{w_v}\ge2$ sends its children to $t_v\prod z_i-1$, with empty product one. Define $P(M,u),Q(M,u)$ as the binary and five source products, including distinguished factors $5^{b_0},2$. The two exact budgets and source equations give
\[
 F=P(xy,u)-1-2^{a_0}x^K=0,\qquad
 G=Q(xy,u)-1-5^{e_0}y^K=0,
\]
where $a_0=\sum_{\rm residual}h_v, e_0=b_0+\sum_{\rm residual}w_v$.

For each realized template, $P,Q$ both depend nontrivially on $u$ over $\mathbb Q(M)$: specialize $M=1,u=-v$ for $v\to+\infty$, and use positivity and monotonicity of every residual operation. The elimination argument of [the common-word theorem](SINGLE_WORD.md) applies *individually* to each template, including nested forks. Over $\mathbb Q(M)(x)$, with $y=M/x$, a common root of the two polynomials would satisfy
\[
       (P(M,u)-1)(Q(M,u)-1)-2^{a_0}5^{e_0}M^K=0.
\]
This polynomial has positive degree in $u$, so such a root would be algebraic over $\mathbb Q(M)$. The first equation would make the independent $x$ algebraic there, a contradiction. Thus $R(x,y)=\operatorname{Res}_u(F,G)$ is a **nonzero** integer polynomial vanishing at the realized $(2^H,5^W)$, although the polynomial need not repeat along the sequence.

Each input polynomial has degree at most $K$ separately in $u,x,y$. This follows by summing occurrence counts over disjoint child subtrees. For the sum-of-absolute-coefficients norm, residual operations satisfy
\[
 \|t_v\prod Z_i-1\|_1\le (t_v+1)\prod\|Z_i\|_1
       \le t_v^2\prod\|Z_i\|_1 ,
\]
and a word insertion satisfies $\|xyZ-u\|_1\le2\|Z\|_1$. All the subtree expressions are nonzero, as their positive specialization shows. The source factors and the monomials $2^{a_0}x^K,5^{e_0}y^K$ have coefficient logarithm at most $E+\log2$. Counting each residual charge once in its own subtree and the direct charge once at the binary product gives
\[
 \log\max(\|F\|_1,\|G\|_1)\le 2E+O_K(1).
\]
The Sylvester determinant has size at most $2K$, so $R$ has individual degrees at most $2K^2$, at most $N_K$ distinct monomials, and
\[
 \log\max |\operatorname{coeff}(R)|\le4KE+O_K(1).                  \tag{2}
\]
All of these bounds are independent of the topology and number of residual rows.

## Diophantine lower bound and conversion to a fraction of the budget

We use the previously proved [moving-coefficient lemma, Section 2](../../Research/2026-12-03/affine-ray-separation/README.md). For bounded degree, any sequence of nonzero integer polynomials with at most $n$ monomials vanishing at $2^H,5^W$, with $T=\min(H\log2,W\log5)\to\infty$, satisfies
\[
    \liminf \frac{\log\max|\operatorname{coeff}|}{T}\ge\frac1{n+1}.
\]
For clarity, its published input is Schlickewei's $p$-adic Subspace Theorem, applied to a primitive vector in dimension one less than the minimum size of a subrelation. The omitted form at each of $2,5,\infty$ is the term of largest local norm among the terms summing to zero. Selection of a minimal subsum on arbitrary infinite subsequences prevents degeneration in a proper subspace. This is the existing December 3 lemma, not a new transcendence estimate. [Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

Consequently for every $0<\delta<1/[4K(N_K+1)]$, equations (2) and that lemma imply $E\ge\delta T-O_{K,\delta}(1)$ uniformly. Indeed any infinite countersequence with unbounded negative difference has $T\to\infty$ after passing to a subsequence; there are only finitely many possible monomial supports. If $T$ is bounded, the same estimate follows by increasing the constant.

Let $K_B,K_5\ge1$ be the numbers of copies on the two sides. At a real residual row one has
\[
       \prod z_i\le t_v\prod z_i-1 \le t_v\prod z_i ,
\]
including empty products. At a collapsed word on a child $z\ge3$,
\[
             (2/3)Mz\le Mz-u\le Mz .
\]
By induction from terminals to roots, for $i=B,5$ the logarithm of the source product (including its distinguished factor) is $K_i L+\varepsilon_i$, with $-K\log(3/2)\le\varepsilon_i\le E+\log2$. But the two exact source products are $2^{a_0}x^K+1$ and $5^{e_0}y^K+1$, respectively. Since $a_0\log2,e_0\log5\le E$,
\[
        K T\ge L-2E-O_K(1).
\]
Inserting this in $E\ge\delta T-O_{K,\delta}(1)$ gives
\[
        E\ge\frac{\delta}{K+2\delta}L-O_{K,\delta}(1).
\]
Letting $L\to\infty$ and then $\delta\uparrow1/[4K(N_K+1)]$ gives (1). Unrelated words, unbounded $K$, or a positive residual share fall outside the exclusion. No explicit threshold or uniform solution to `H2` follows.

The actual five unitary-perfect controls and the resultant recursion have independent checks in [the accompanying controls](verify_support_cuts.py). The subspace theorem and the asymptotic conclusion above are paper arguments.

## Unequal multiplier totals and moving affine differences

The same uniform estimate applies to $K$ distinct unary segments, with at least one on each side, whose words may be unrelated. Write the $i$th affine map as $z\mapsto M_i z-A_i$, where $M_i=2^{H_i}5^{W_i}$ and $0\le A_i<M_i$. With $H=\min H_i,\ W=\min W_i,\ M=2^H5^W$, put
\[
 s_i=M_i/M,\quad d=\operatorname{lcm}_i(s_i),\quad
 U=\min_i(d A_i/s_i),\qquad
 \Delta_i=d A_i/s_i-U .
\]
These are nonnegative integers, with $s_i,d$ positive. Here $E$ is the actual log-charge of all residual rows and the direct five charge, as above. Define
\[
  J=E+(K+1)\sum_{i=1}^K\log s_i+
                 \sum_{i=1}^K\log(1+\Delta_i).
\]
For any sequence with $K$ fixed and $L=\log M\to\infty$ one has
\[
       \liminf\frac{J}{L}\ \ge\ \frac1{4K^2(N_K+1)+2}.                    \tag{3}
\]
Thus on a moving, possibly branched scaffold whose own charge and within-source and between-source spreads are $o(L)$, at least one difference of normalized affine errors after denominator clearing grows exponentially in $L$. More explicitly, in that regime $\liminf \max_i\log(1+\Delta_i)/L\ge 1/[K(4K^2(N_K+1)+2)]$. The December 3 result proves a stronger constant on its fixed terminal-extension templates. Formula (3) allows the scaffold itself to change and the segments to sit above or below forks.

Indeed substitute $z\mapsto s_i xy z-(s_i/d)(u+\Delta_i)$ at each slot, giving the true map at $u=U$. The resulting source polynomials have rational coefficients. The same specialization $M=1,u\to-\infty$ makes both source products unbounded and positive, since each occurrence has an increasing affine dependence on $-u$ with strictly positive coefficient and all undisturbed subtrees are positive. The same rational-function-field proof gives a nonzero resultant. The global exponent offsets in $F,G$ now additionally contain $\sum(H_i-H),\sum(W_i-W)$, so their coefficient logarithms are bounded by $E+\sum_i\log s_i$.

For denominator clearing, represent a rational polynomial as $P/D$ with $P$ integral, $D$ a positive integer, without reducing common factors, and use $V=\max(\|P\|_1,D)$. A residual vertex multiplies the product of the child $V$'s by at most $t_v+1$. A slot sends the pair to
\[
 \big(s_i[dxy P-D(u+\Delta_i)],\,dD\big),
\]
thus multiplying $V$ by at most $2s_i d(1+\Delta_i)$. Each source denominator divides $d^K$, with $\log d\le\sum_i\log s_i$. Consequently the logarithms of the norms of the cleared source polynomials are bounded by $2J+O_K(1)$; for the source-offset term one uses its own denominator bound $d^K$. Clearing does not change coordinate degrees. Each true slot output lies between $(2/3)s_i M z$ and $s_i M z$. Therefore both source products have logarithm at least $K_i L-O_K(1)$, and the same argument gives $KT\ge L-2J-O_K(1)$. Substituting $J$ for $E$ in (2) and the subsequent argument proves (3). When all maps coincide, $s_i=1$ and $\Delta_i=0$, so it includes (1).

[Exact moving-word verifier](verify_moving_word.py) · [replay transcript](MOVING_WORD_LOG.txt). The four Wall cases include simultaneous nonempty binary $37\to19$ and five-side $313\to157$ words, unequal errors, and nested slots. Four changing symbolic scaffolds test multivariate degrees, norm bounds, the source lower bound, nonzero resultants and 32 independent specialized Sylvester determinants over all eight cases. The five known numbers satisfy the exact unitary product controls. No numerical check is used to prove the asymptotic estimate.

[MovingWordBudget.lean](MovingWordBudget.lean) formalizes the local residual-row and word inequalities and propagates them through arbitrary nested forks to prove $(2M)^k\le3^k p$ for the complete numerical source product $p$ carrying $k$ slots. [Lean 4.33.1 axiom audit and kernel replay](MOVING_WORD_KERNEL.txt). Elimination and the Diophantine height bound remain paper proofs.
