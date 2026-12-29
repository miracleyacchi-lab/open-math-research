# Four-factor near-unbalanced band from two opposite tangent stars

Scope: all ranks in the band below, over characteristic zero. This is a mathematical proof using a finite table of eight base and six pole determinants; no Lean verification or claim of literature priority. No H3 closure hypothesis.

**Theorem.** Let $a,b,c\ge2$ be vector dimensions, $N=abc$, $S=a+b+c-3$, and $R=N-S-1$. For every fourth vector dimension $d$ satisfying
$$R-\lfloor R/(S+1)\rfloor\le d\le R,$$
all secants of $X=\operatorname{Seg}(\mathbf P^{a-1}\times\mathbf P^{b-1}\times\mathbf P^{c-1}\times\mathbf P^{d-1})$ have expected dimension. In particular $d=abc-a-b-c+1$ is in the band because $N\ge 2(S+1)$, which follows from equality at $a=b=c=2$ and monotone increments.

These formats are balanced and outside the four-factor exception in AOP. Indeed $d\le N-S-1$ is below the balanced upper bound $N-S+1$ in vector notation. The lower bound $R-\lfloor R/(S+1)\rfloor=\lceil RS/(S+1)\rceil$ is strictly larger than $m=\max(a,b,c)$: $R=abc-a-b-c+2\ge3m-2$ since, with $m$ fixed, the expression is minimized at the other two dimensions $2,2$; $S\ge m+1$; hence $RS/(S+1)\ge (3m-2)(m+1)/(m+2)>m$ for $m\ge 2$. Thus the two largest dimensions differ.

## 1. Exact reduction to conormal independence at R marks

Write $U=\mathbf C^{a}\otimes\mathbf C^{b}\otimes\mathbf C^{c}$, $W=\mathbf C^d$, and $Y=\operatorname{Seg}(\mathbf P^{a-1}\times\mathbf P^{b-1}\times\mathbf P^{c-1})$. Use affine tangent spaces to the cones. For independent nonzero pure vectors $y_i\in U$, $P=\langle y_i\rangle$, and nonzero marks $w_i\in W$, set $Q=U/P$ and $U_i=(\widehat T_{y_i}Y+P)/P\subset Q$. The tangent sum at $y_i\otimes w_i$ contains $P\otimes W$, and modulo $P\otimes W$ it is the image of
$$\bigoplus_i U_i\longrightarrow Q\otimes W,\quad (u_i)\longmapsto \sum_i u_i\otimes w_i.$$
This is the product-rule identity for the Segre parametrization.

For any one $i$, fix $y_i$. The pure vectors span the quotient of $U$ by $\widehat T_{y_i}Y$ (because they span $U$), and for $r=R$ or $R+1$ we can choose the remaining $r-1\le N-(S+1)$ pure vectors with independent images there. It follows that $\dim P=r$ and $\dim U_i=S$ generically for these values of $r$, for all $i$ simultaneously. More explicitly, independence is a nonempty Zariski-open condition for each $i$ on the full irreducible product of nonzero vector factor tuples, and finitely many such opens intersect.

At $r=R+1=N-S$, these conditions give $U_i=Q$ for all $i$. Choose $w_i$ spanning $W$; then the tangent sum spans $U\otimes W$. At $r=R$, $Q$ has dimension $S+1$. Sections 2–4 prove the following stronger property: at a general tuple of $R$ marks, for every subset $I$ of $S+1$ marks, $\bigcap_{i\in I}U_i=0$. It suffices to exhibit a specialization for one given subset, with its $U_i$ of dimension $S$: the desired intersection condition is open on the quotient rank chart, and permutations give nonempty opens for every subset. Intersect all these finitely many nonempty opens and the previous generic rank opens on the same irreducible parameter space.

Put $k=R-d$. For $k=0$ choose all $R$ last-factor directions independent. For $k>0$ use $R\ge k(S+1)$ to partition the $R$ marks into $k$ groups $G$ each of size at least $S+1$ (choose $S+1$ in the first $k-1$ groups and put all remaining in the last). Decompose $W=\bigoplus_G W_G$ with $\dim W_G=|G|-1$; the dimensions sum to $R-k=d$. In each group choose its $w_i\in W_G$ to have one relation, with every coefficient nonzero, e.g. a basis and the sum of that basis. The kernel of the quotient map above is then the direct sum over groups of $\bigcap_{i\in G}U_i$: within a group the first $|G|-1$ vectors form a basis, so each kernel tuple is a scalar multiple of the same $Q$-vector in each slot, with prescribed nonzero scalars. The intersection for a group is zero by its subset of size $S+1$. Thus the tangent sum has dimension $R(d+S)$, and
$$Nd-R(d+S)=R-k(S+1)\ge 0,\qquad (R+1)(d+S)-Nd=(k+1)S>0.$$
If the first gap is zero, rank $R$ already fills. Otherwise $R,R+1$ are floor/ceiling critical ranks. Lower ranks follow by restricting an independent tangent sum to a subset, and higher ranks by retaining the spanning tangent sum. The generic tangent dimension is the affine secant dimension (Terracini in characteristic zero, or the differential of the sum-of-pure-tensors map). Subtract 1 for the projective dimension.

## 2. Two opposite tangent stars and exact conormal formula

Use coordinate indices 0,1 in the first three factors. Let $K$ be the union of the Hamming radius-one stars about $000$ and $111$, disjoint and each of size $S+1$. Let $P_0$ be the span of the coordinate tensors outside $K$ and choose these $N-2(S+1)$ coordinate pure vectors as extra marks. In the chart whose first coordinates are 1, let the second coordinates be $A,B,C$, and write the remaining $S-3$ coordinates as $x_e$. Tail $e$ has type $i(e)$ equal to its corresponding axis, A/B/C. The projection of a parametrized pure tensor to $U/P_0$, with rows reordered, is precisely
$$F(A,B,C,x)=\big(p(A,B,C),(x_e,x_es_{i(e)}(A,B,C))_e\big),\qquad p=(1,A)\otimes(1,B)\otimes(1,C),\qquad (s_A,s_B,s_C)=(BC,AC,AB).$$
Choose four base marks $B_j$ with all tails zero, and one mark for every tail $e$ with base $v_e$, $x_e=1$, and all other tails zero. The seeds number $S+1$, so with the extra coordinate marks the total is $R$. The seeds have independent images in $U/P_0$ because each tail mark uses a separate nonzero two-coordinate block, and the four base vectors are linearly independent. Let $V\subset(\mathbf C^8)^*$ be the 4-dimensional annihilator of the four core vectors $p(B_j)$. Every linear form in $Q^*$ has the following evaluation on $F$ for exactly one $(\ell,(\rho_e)_e)\in V\oplus\mathbf C^{S-3}$:
$$L(F)=\ell(p)+\sum_e x_e[-\ell(p(v_e))+\rho_e(s_{i(e)}-s_{i(e)}(v_e))].$$
For convenience require $s_{i(e)}(v)\ne s_{i(e)}(v_e)$ at every other base/tail mark $v$, except for designated limiting pair collisions below. The conormal at a base mark $B_j$ is given by $\ell$ annihilating all three derivatives of $p$ there, with
$$\rho_e=\ell(p(v_e))/(s_{i(e)}(B_j)-s_{i(e)}(v_e)).$$
At tail mark $f$, its conormal is described by
$$\ell(p(v_f))=0,\qquad d(\ell\circ p)(v_f)+\rho_f\,ds_{i(f)}(v_f)=0,\qquad \rho_e=\ell(p(v_e))/(s_{i(e)}(v_f)-s_{i(e)}(v_e))\ (e\ne f).$$
Hence for $ds_{i(f)}\ne 0$, the admissible $\ell$ annihilate $p(v_f)$ and the two differentiated core directions in $\ker ds_{i(f)}$; the own $\rho_f$ is determined by the remaining differentiated direction. Whenever this core-annihilator is a line, its generator and own coefficient depend only on $v_f$ and the four base marks. In that situation a nonsingular matrix of all $S+1$ seed conormals proves that the seed $U_i$ are hyperplanes with trivial intersection.

There is no assertion that the extra coordinate-mark $U_i$ attain dimension $S$ at this specialization. Instead choose the quotient chart using independence of the specialized $R$ marks, then a pivot chart of the rank-$S$ seed tangent maps; these define the conormal lines regularly there. Nonzero determinant is open on that chart. This is the seed open used in §1, where we intersect with the all-mark generic maximal-rank open.

## 3. Eight exact parity starts

Use the four core base marks
$$B=((1,1,5),(4,32,12),(42,23,16),(44,39,34)).$$
For each axis type that has an odd number of tails reserve one singleton. Its core may be fixed respectively to $v_A=(41,19,22)$, $v_B=(1,19,34)$, $v_C=(26,10,33)$. For any singleton subset $J$, put $S_0=3+|J|$. Form $\{F_i\}_{i=0}^{S_0}$ in order (the four base marks, then the retained tail marks in ascending type), in $K_0$ of dimension $2(S_0+1)$. The determinant that certifies the parity start is the square matrix of size $2(S_0+1)S_0$ whose columns in order are:

1. For each $i$ in mark order, $F_i\otimes e_j$ for $j=0,\ldots,S_0-1$.
2. For each $i$ in mark order, $\partial_j F_i\otimes w_i$ for each chart variable in order $A,B,C,x_e$ ascending by tail, with $w_i=e_i$ if $i<S_0$, and $w_{S_0}=\sum_j e_j$.

Row order is $K_0$ coordinate then the $\mathbf C^{S_0}$ coordinate; the former has the binary cube lexicographically and then two coordinates per tail in ascending type. The arithmetic checker reproduces, modulo 251, the determinant table by singleton bitmask (A bit 0, B bit 1, C bit 2):
~~~
mask     0   1   2    3    4    5    6    7
det      78  7   9   214  221  122  149  201
~~~
It checks the three scalar lists are pairwise distinct among these seven listed marks. Full rank implies that the $F_i$ are independent and all seed quotient tangent images have dimension $S_0$ (otherwise the $S_0(S_0+1)$ derivative columns modulo the first column block could not be independent). The final-factor one-relation argument then shows their intersection is zero, so the parity conormal matrix is nonsingular. In particular four independent core vectors, base cores with one-dimensional conormal, and all reserved singleton cores with one-dimensional conormal are established, including the empty singleton pattern.

## 4. Arbitrarily many paired tails by exact determinant poles

After reserving at most one singleton per type, pair the remaining tails within type. For a type A pair choose base $(\alpha,t,t)$ for its first mark and $(\alpha,-t+\varepsilon,-t+\varepsilon)$ for its second, with $\alpha,t\ne0$; permute axes for type B or C. At $\varepsilon=0$ the intended scalar collision is the equality of $s_A=t^2$ between these two. The cross coefficients in the two rows have denominators $\pm(2t\varepsilon-\varepsilon^2)$. Their limiting numerators are both nonzero if the following oriented determinants are both nonzero: the eight columns
$$p(B_1),\ldots,p(B_4),p(v_f),\partial_A p(v_f),(\partial_B-\partial_C)p(v_f),p(v_e),$$
where $v_f=(\alpha,t,t)$ and $v_e=(\alpha,-t,-t)$, and conversely. In either orientation these determinants are polynomial in $(\alpha,t)$, and are not identically zero: at $\alpha=11,t=7$ their mod-251 values across A+, A−, B+, B−, C+, C− are $138,105,53,216,101,174$ (take the difference in increasing order of the other two axes). They establish both that the core line is regular at the limiting point and that its value on the other pair point is nonzero. The own coefficient stays regular since the type scalar differential is nonzero at each limiting own point, e.g. $ds_A=t(dB+dC)$ with sign depending on the endpoint.

For many pairs choose all $(\alpha,t)$ jointly in the above nonzero-minor opens and exclude all unintended scalar equalities. The unintended cross-pair/base/singleton exclusions are proper: as functions of an independent pair's variables, its own scalar is $t^2$ and the others are $\pm\alpha t$, both nonconstant; within a pair the ignored other scalar values are opposite and nonzero. Choosing a point in this nonempty intersection of opens is possible over $\mathbf Q$ by polynomial nonvanishing on affine space over an infinite field. Normalize each core null-line on a regular chart (e.g. choose a nonvanishing cofactor); the base and singleton rows stay fixed for retained columns. In the full conormal determinant in columns $(V,\rho)$, each selected pair contributes exactly two simple-pole entries at $\varepsilon=0$, in its two off-diagonal pair positions. All other entries are regular. With $m$ pairs, the coefficient of $\varepsilon^{-2m}$ is up to sign the product of those $2m$ nonzero residues times the determinant on the base and retained singleton rows/columns. Indeed all the pole cells have distinct rows and columns, and attaining pole order $2m$ requires selecting every one of them; the leftover determinant is exactly the parity start, since the core line constraints and retained coefficients are independent of extra marks. Thus the full determinant is a nonzero rational function of $\varepsilon$, and has a nonzero value away from its poles on $\mathbf Q$. This completes the seed condition for arbitrarily many pairs and proves the entire band.

## Reuse and Lean verification plan

All finite checks are modular reductions of explicit integer matrices, so nonzero residues are rigorous in characteristic zero. The general proof uses only quotient-tangent block algebra, a rank-open intersection on one parameter space, and leading coefficients of the displayed rational matrix. The three-factor H3 work already proves principal-open coexistence for genuine child matrices at common parameters (LeanWave26/Core/AOPFoundations and Addendum/Core/AOPClosure); it may supply a pattern for the open-intersection argument. It supplies neither the new conormal determinant nor this four-factor theorem. No computer exhaustion is extrapolated.

References: Abo–Ottaviani–Peterson, Induction for secant varieties of Segre varieties, https://arxiv.org/abs/math/0607191 (§4, Q6.6); Chiantini–Ottaviani, On generic identifiability of 3-tensors of small rank, https://arxiv.org/abs/1103.2696 (classical three-factor almost-unbalanced exceptions and boundary); Jagiełła–Jelisiejew, Unrestrictions and concise secant varieties, https://arxiv.org/abs/2604.24879 (§4, bibliography and classification status). No exhaustive priority claim.
