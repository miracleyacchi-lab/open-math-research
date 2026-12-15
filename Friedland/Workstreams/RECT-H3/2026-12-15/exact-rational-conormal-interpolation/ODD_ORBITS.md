# Punctured cyclic orbits at residue $(d+1)/2$

**Scope.** Paper proof for an unbounded collection of [RECT-H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3) formats, not a proof of the entire conjecture or a Lean verification. Base: [0f2f7ac7](https://github.com/miracleyacchi-lab/open-math-research/tree/0f2f7ac7d648c33323414077eaeeae345749a62d/Friedland). The method works at a non-half-integral ratio and repairs the rounding loss with an actual shared rank-one evaluation.

## Theorem

Let $d\ge5$ be odd, $k\ge1$ and $n=kd+(d+1)/2\le\min(A,B)$. In $A\times B\times d$, there exist $n$ genuine three-arm tangent spaces and $t$ external third arms spanning the whole tensor space if and only if
\[
 dt\ \ge\ dAB-n(A+B+d-2).
\]
An external arm consists of one pair of fixed first and second factors tensored with the full third space. The lower bound is just dimension.

For a permutation $(A,B,C)$ of a target triple, put $r=\lceil ABC/(A+B+C-2)\rceil$. Partition $C$ into positive widths $d_i$, with $n_i$ marks per block, $\sum n_i\le r$. Use any established local blocks, including this theorem whenever $n_i(A+B-2)\ge d_i(AB-r)$ with the above hypotheses. Other marks supply the external arms. The local nonzero minors are polynomials on the **same** affine parameter space of factors: each third factor is supported on its own block, and only the shared first and second factors of the other points are used in a given block. The product of these minors is nonzero. First and second tangent variations stay in the assigned block, while third variations are independent across blocks. Unused labels can be assigned as extra external arms. Thus the original Jacobian spans. A nonzero $ABC$-minor has total degree at most $2ABC$; repeated univariate interpolation produces factors on $\{0,\dots,2ABC\}$, fixed before the arbitrary target tensor.

**Perfect family.** For every odd $d\ge5$ and $u\ge0$ take
\[
 a=(3d+1)/2,\quad b=a+1+ud,\quad G=b-3-u,\quad c=dG,\quad r=aG.
\]
Indeed $L=a+b-2=(3+u)d$, $L+c=db$, and $4\le a\le b<c<(a-1)(b-1)$: the upper gap is $(a-1-d)b+L-a+1=(a-1-d)b+b-1>0$, and $c-b=(d-1)(a+1)-3d+ud(d-2)>0$. Use $G$ copies of the width-$d$ block with $a$ marks. In a disjoint largest-axis split the dimension budget is tight, so every length must be divisible by $d$ as $\gcd(a,d)=1$; under the diagonal mark limit $n_i\le a$ only length $d$ works. This is outside the prior residue-$0,1,2$ tests on that axis. This comparison does not rule out unrelated proofs. Examples: $(8,9,30)$ and $(11,12,63)$.

## 1. The required core

Set
\[
 q=(d+1)/2,\quad K=d+q=3q-1,\quad p=q-1.
\]
Write $H$ for the $d$-dimensional space of third covectors and $\lambda_i\in H^*$ for general marks indexed by $\mathbb Z/K$. Place the $K$ tangents at matched coordinate pairs with those third factors. A conormal on the special square is a $K\times K$ array $M$ of elements of $H$ with
\[
 M_{ii}=0,\qquad \lambda_i(M_{ij})=\lambda_j(M_{ij})=0.
\]
One external arm evaluates $x^t M y$ in $H$. We will kill this core with
\[
 t_0=(K-3)(K-1)-1
 =\left\lceil K(K-1)(d-2)/d\right\rceil
\]
arms, and the core together with an extra singly marked row with exactly $t_0+K-2$ arms. The latter is an exact square system: $dt_0-K(K-1)(d-2)=p$ and $K(d-1)-d(K-2)=p$.

## 2. Offset lemma

Choose general vectors $w_j\in\mathbb C^3$ for $j\ne0$. For any nonzero $z\in\mathbb Z/K$, consider linear maps $U:\mathbb C^3\to H$ satisfying
\[
 \lambda_j(Uw_j)=\lambda_{j-z}(Uw_j)=0\quad(j\ne0).
\]
Their space is a line, and for a generator $U_z$ the two covectors $\lambda_0 U_z,\lambda_{-z}U_z$ are independent.

**Proof.** Write $f_i=\lambda_iU$. For $i\ne0,-z$ these are multiples of $m_i=w_i\times w_{i+z}$ (using the coordinate pairing); $f_0$ annihilates $w_z$, and $f_{-z}$ annihilates $w_{-z}$. The only compatibility conditions are $\sum_i v_i\otimes f_i=0$, where the columns $v_i\in\mathbb C^q$ form a relation matrix for the $\lambda_i$. Conversely any rank-$q$ matrix of these columns can be used, by taking a basis of its kernel to form the matrix with rows $\lambda_i$.

Any three $m_i$ arising from distinct unordered pairs are independent for general $w$. Indeed the graph of three such edges has maximum degree two. Assign the edges three distinct coordinate normals. At any vertex of degree two take the coordinate vector missing from its two incident normals; at a leaf take the complementary coordinate on its edge, so that the two endpoints span its normal plane. For an isolated edge choose both complementary coordinates. Two adjacent degree-two vertices receive distinct coordinates because their other incident edges are different. This specialization proves nonvanishing for the triple. Also any three distinct $w_j$ are independent for general data.

Partition the $K-2=3(q-1)$ ordinary indices into triples with distinct unordered pairs. Unless $2z=0$ there are no duplicates. If $2z=0$, the pairs occur twice; $q$ is odd since $K$ is even, and there are $3(q-1)/2\ge3$ distinct pairs. Repeat their list twice in the same order and group consecutive triples. Reserve one triple $I$. Assign each other triple its own $v_i=e_\ell$, $\ell=3,\ldots,q$; the corresponding $f_i$ must vanish. Use $v_0=e_1$, $v_{-z}=e_2$, $v_i=e_1+c_i e_2$ for $i\in I$ with general distinct nonzero $c_i$. Thus, writing $f_i=t_i m_i$ in $I$,
\[
 f_0=-\sum_{i\in I} t_i m_i,\qquad f_{-z}=-\sum_{i\in I} c_i t_i m_i .
\]
Their two prescribed annihilations impose two independent equations: in either row at most one coefficient vanishes, because $z$ (respectively $-z$) is incident to at most one retained edge, and the $c_i$ are general. No column vanishes in both rows: an edge containing both $z,-z$ is possible if $3z=0$. In that exceptional case **do not include that edge in the reserved triple**; there are at least six ordinary indices, and no duplicates for order three. For a half turn neither endpoint appears in a retained edge. The one-dimensional kernel has at least two nonzero entries, whence $f_0,f_{-z}$ are independent by distinctness of the $c_i$ and independence of the three $m_i$. The upper rank and independence properties are open conditions (use maximal minors for a kernel generator); the dimension is at least one by $3d-2(K-1)=1$. The finitely many offsets therefore work simultaneously for general shared $\lambda,w$.

## 3. The last orbit and distinct poles

Fix $\omega$ a primitive $K$th root. For each evaluation pair $(x,y)$ its orbit at phase $l$ has factors $(\omega^{-li}x_i)_i,(\omega^{lj}y_j)_j$. Its values are the Fourier transform of the $K-1$ offset vectors
\[
 F_z=\sum_{j} x_{j-z} y_j M_{j-z,j},\qquad z\ne0 .
\]
Their frequency-zero term is absent; the sum over phases is zero. Thus any $K-1$ phases suffice to impose all offset equations.

First take $K-4$ orbits of $K-1$ phases each, with $x$ all ones and $y$ a basis of the vectors satisfying $y_0=0,\ \sum_{j\ne0}y_jw_j=0$. Their kernel in offset $z$ has entries
\[
 M_{-z,0}\in\ker\lambda_0\cap\ker\lambda_{-z},\qquad
 M_{j-z,j}=s_zU_zw_j\quad (j\ne0).
\]
Now use one last pair $(x,y)$ with general coordinates. Its offset map is injective on that residual space and maps it onto the hyperplane of equation
\[
 \alpha_z=\lambda_{-z}-(Q_z/P_z)\lambda_0,\quad
 P_z=\sum_{j\ne0} x_{j-z} y_j\,\lambda_0(U_z w_j),\quad
 Q_z=\sum_{j\ne0} x_{j-z} y_j\,\lambda_{-z}(U_z w_j).
\]
Indeed the column-zero entries map by nonzero scalars and $P_z\ne0$ generically. Every $P_z$ has at least $K-3$ terms by general position of $w_j$, hence is an irreducible bilinear polynomial (its coefficient matrix has rank at least two). Distinct $P_z$ have disjoint monomial supports. Also $P_z$ does not divide $Q_z$ by the independent projections in §2. Thus no nontrivial constant linear combination of the ratios $Q_z/P_z$ can be constant: multiply by the product of denominators and reduce modulo each prime $P_z$.

It follows that every $d$ rows of the matrix $\alpha=(\alpha_z)_{z\ne0}$ are independent for general $x,y$. For the chosen rows the $\lambda_{-z}$ are a basis, and writing $\lambda_0=\sum a_z\lambda_{-z}$, the determinant ratio is $1-\sum a_z Q_z/P_z\ne0$.

Keep only phases $2,\ldots,K-1$ of this final orbit. If they all vanish, its phase values at $0,1$ are opposite. Fourier inversion gives $F_z=(1-\omega^{-z})U/K$ for a single $U\in H$. Hence $\alpha_z(U)=0$ for every $z$, so $U=0$. Offset injectivity kills the core. This costs $(K-4)(K-1)+K-2=t_0$ arms.

## 4. Simultaneous rounding repair

Add one extra row of entries $N_j\in\ker\lambda_j$ (transpose both factors first if a column is needed). Modify the kept phase $2$ of the last orbit by using coefficient $1$ on the extra row of the first factor. Only this kept phase is changed. Its additional output is $V=\sum_j\omega^{2j} y_j N_j$. If the modified system vanishes, the pure core phase values at $0,1,2$ are $U+V,-U,-V$ respectively. Fourier inversion now gives
\[
 \alpha_z(U)+(1+\omega^{-z})\alpha_z(V)=0 \qquad (z\ne0).
\]
Put $D=\mathrm{diag}(1+\omega^{-z})_{z\ne0}$. The matrix $[\alpha,D\alpha]$ has full row rank $K-1$: restrict both inputs to $\ker\lambda_0$, where the rows are just the general $\lambda_{-z}$ restricted to that hyperplane and their corresponding multiples. To see full row rank, assign the $K-1\le2(d-1)$ restricted rows to coordinate covectors, at most twice each; the multipliers are distinct. This proves the requisite generic open condition. Since $\alpha$ has rank $d$, the map $V\mapsto D\alpha V\bmod\mathrm{im}\,\alpha$ is onto a $p$-space.

Choose a basis among the $\lambda_i$ and then $q=d-p$ of that basis, indexed by $J$, so that $F=\bigcap_{j\in J}\ker\lambda_j$ maps isomorphically onto the quotient: select $p$ dual basis columns with independent images. Use $K-2$ pure extra-row evaluations (differences) to make $N_j$ constant on $J$ and constant on its complement. The latter constant is zero because the complement has $d$ general labels; the former belongs to $F$. As $\sum_{j\in J}\omega^{2j}y_j\ne0$ for every such subset for general $y$, the output $V$ parametrizes $F$ isomorphically. The displayed equations force $V=0$ and then $U=0$, proving joint injectivity at exact cost.

## 5. Completion

Use $n$ matched coordinate marks, grouped into $k-1$ ordinary groups of size $d$ and the special group of size $K$. As in the [odd cross and mixed-strip theorem](https://github.com/miracleyacchi-lab/open-math-research/blob/0f2f7ac7d648c33323414077eaeeae345749a62d/Friedland/Workstreams/RECT-H3/2026-12-14/odd-cross-and-optimal-mixed/PROOF.md), each ordered cross rectangle with a side $d$ and the other at least $d$ is killed at exact dimension divided by $d$. Ordinary internal cores have the same property: take their marks as a basis, so each scalar slice is supported on $(d-1)(d-2)$ positions; the corresponding many generic rank-one evaluations are sufficient simultaneously on every slice. Kill all unmarked corners by coordinate evaluations. The nonempty minor opens in the shared marks intersect; they do not require the separate specializations to coincide.

There are $s=A+B-2n$ singly marked strip lines, each with $n$ cells. Combine the two strips by transposing one as in the cited mixed-strip theorem: any shared marked vector and arbitrary unmarked coefficients on the two sides give a single actual evaluation after the doubly marked core and unmarked corner are zero. The cost on $s'$ remaining lines is $ns'-\lfloor ns'/d\rfloor$ by that theorem (also [exact strip, §1](https://github.com/miracleyacchi-lab/open-math-research/blob/0f2f7ac7d648c33323414077eaeeae345749a62d/Friedland/Workstreams/RECT-H3/2026-12-15/matroid-dense-network/PROOF.md)). Write $s=vd+e$, $0\le e<d$. If $e$ is even, $(ns\bmod d)=e/2$, so the spare $p$ scalar equations on the special core and the $e/2$ spare strip equations total less than $d$. If $e$ is odd, use §4 with one strip line on the special group, and kill its ordinary-group cells at $d-1$ evaluations per group (differences); all these operations are supported on that line and the special square, or on its ordinary cells alone. This part is exactly square. The remaining $s-1$ lines have even remainder and incur only one final rounding. Thus the total is the ceiling of the full conormal dimension divided by $d$, proving the theorem.

No assertion is made for arbitrary other residues, for all allocations beyond $n\le\min(A,B)$, or for all of H3. The construction uses actual cyclic evaluation pairs, not a tropical independence heuristic. Context: [Friedland, Conjecture 5.1](https://arxiv.org/abs/0805.3777), [Abo–Ottaviani–Peterson](https://arxiv.org/abs/math/0607191), [Draisma's different tropical approach](https://arxiv.org/abs/math/0605345).
