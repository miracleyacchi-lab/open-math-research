# Two Fourier holes and recovery of the mixed rounding loss in RECT-H3

**Status.** Complex paper proof for an unbounded subfamily of [H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3), not a full H3 or a Lean proof. The [official definition](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.lean) read here has file blob e14cfa345c4ce68b585750a8d302e50e45d18b4e. Research base 8c90f442e01f04626716a235d2b2e1dad5826a9b.

## Theorem and application

Let $d\ge5$ be odd and $n=kd+2\le\min(A,B)$, $k\ge1$. Then $n$ genuine three-arm tangents in format $A\times B\times d$ and $t$ external third arms (one common first/second factor pair per external arm) span the whole space for suitable factors **if and only if**
\[
 dt\ge dAB-n(A+B+d-2).
\]
The earlier [odd projective-frame proof](https://github.com/miracleyacchi-lab/open-math-research/blob/8c90f442e01f04626716a235d2b2e1dad5826a9b/Friedland/Workstreams/RECT-H3/2026-12-14/odd-frame-fourier-perturbation/PROOF.md) treats $n=kd+1$. Two holes produce a new obstruction: the special core has four spare scalar equations, and mixed strips can require all four.

For any permutation $(A,B,C)$ of an H3 triple, let $r=\lceil ABC/(A+B+C-2)\rceil$, and split $C$ into lengths $d_i$. Each length can now use $n_i=k_i d_i+2$ in the above range if $n_i(A+B-2)\ge d_i(AB-r)$. Other proved local blocks can be mixed in. If $\sum n_i\le r$, assign labels to the blocks and put each third factor in that block. All other labels supply external third arms there. The local full-rank minors are nonzero polynomials on the **same** affine factor space; their product is nonzero. First and second variations stay in their own block, and third variations may be taken independently in each block. Surplus labels only help. The original maximal Jacobian minor has degree at most $2ABC$; univariate interpolation in succession gives nonzero evaluation on $\{0,\ldots,2ABC\}$ in each variable. This supplies exactly the stipulated $\mathrm{Fin}(2abc+1)$ factors, fixed before the arbitrary complex tensor, in the original order after undoing the permutation.

In particular for **every odd $d\ge5$ and integer $T\ge2$**, put
\[
 a=d+2,\qquad b=Td,\qquad G=T(d-1)-1,\qquad c=dG,\qquad r=(d+2)G.
\]
Here $4\le a\le b<c<(a-1)(b-1)$, $a+b+c-2=Td^2$, and the parameter count is perfect. Use $G$ blocks of length $d$ with $d+2$ labels apiece. For a pure split of the largest axis the sum of the local dimension bounds is tight, so every block length must be a multiple of $d$ since $\gcd(d,d+2)=1$. The bound $n_i\le a$ then forces length $d$ and $n_i=d+2$, outside the preceding residue-0 and residue-1 block test on this axis. This comparison is not a claim of archive-wide novelty. For example $(a,b,c)=(7,10,35)$ has $r=49$.

## 1. Reduction to a special core and a strip

Take marks $(e_i,f_i,z_i)$ for $n$ distinct matched coordinate pairs. A conormal is an $A$ by $B$ matrix of covectors on $\mathbb C^d$. Marked diagonal cells are zero; a marked row or column annihilates the corresponding $z_i$. Off-diagonal doubly marked cells have dimension $d-2$ for pairwise independent marks, singly marked cells $d-1$, and corner cells $d$. The sum is $dAB-n(A+B+d-2)$. An external pair imposes the $d$ scalar equations $x^t M y=0$. Dimension gives necessity also for arbitrary tangents.

Partition the matched labels into $k-1$ ordinary groups of size $d$ and one special group of size $N=d+2=2m+1$. All unmarked corner cells are killed individually. All ordered rectangles between groups and each ordinary internal core are killed at exact cost dimension divided by $d$ by the [odd cross theorem and ordinary core argument](https://github.com/miracleyacchi-lab/open-math-research/blob/8c90f442e01f04626716a235d2b2e1dad5826a9b/Friedland/Workstreams/RECT-H3/2026-12-14/odd-cross-and-optimal-mixed/PROOF.md). Indeed each cross rectangle has a side of size $d$ and other side at least $d$. These nonempty minor-opens on the common marks may be intersected with the one constructed below; no genericity of a particular Fourier configuration for those cross arguments is assumed.

The two mixed strips can be regarded, after transposing one, as a single $S$ by $n$ strip, $S=A+B-2n$. Its column $j$ annihilates $z_j$. A strip evaluation with marked coefficients $v$ and unmarked coefficients $u$ is obtained by putting $v$ on the marked portion of both long factors, and the two parts of $u$ on their respective unmarked portions. It may also evaluate the special core, which we **retain** in the simultaneous system. Corner and other doubly marked cells have already vanished.

## 2. Fourier sectors on the special core

Index the $N$ marks by $\mathbb Z/N$ and take a primitive $N$th root $\omega$. Let $K=(\mathbb Z/N)\setminus\{0,-2\}$, and take $z_i=(\omega^{ik})_{k\in K}$. Every $d$ are independent: a vector annihilating the $d$ columns is a linear combination of the two missing inverse Fourier characters. It cannot vanish on two distinct indices unless zero, since squaring permutes the $N$th roots.

Write $M_{ij,k}=\sum_{p,q} F_{pqk}\omega^{ip+jq}$. For fixed $p,q$ all the $F_{pqk}$ are read by one rank-one evaluation using the two inverse Fourier vectors. Use coordinates
\[
 p=r-l,\qquad q=r+l,\qquad p+q+k=2s \pmod N .
\]
These define the center $r$, offset $l$ and sector $s$ uniquely. In sector $s$ the absent centers are $s,s+1$. The marked row equations, column equations and diagonal equations are precisely the zero sums at every fixed $q$, fixed $p$, and fixed $r$ respectively within that sector: this follows by taking the Fourier transform of $\sum_k M_{ij,k}\omega^{ik}=0$, its column analogue, and $M_{ii,k}=0$ for all $k$.

Keep all positions with $l=-1,0,1$ and two extra positions $(r,l)=(0,\pm m)$. Read all other positions. This costs
\[
 t_0=N^2-3N-2,\qquad d t_0-N(N-1)(d-2)=4.
\]
For any sector let $A_r,B_r$ be the entries with offsets $1,-1$, respectively, $U=A+B$, $V=A-B$. Any entry of offset $l$ with $2\le |l|\le m$ is denoted $w_{r,l}$, using the representative in $[-m,m]$. All absent entries are treated as zero. The offset-zero entries are determined by the center sums. The remaining row and column sums give
\[
 U_i=u_0-\sum_{r,l}w_{r,l}P_{|l|}(i-r),\quad
 V_i=v_0-\sum_{r,l}\mathrm{sgn}(l)w_{r,l}Q_{|l|}(i-r),
\]
where $P_j(t)=\max(0,j-|t|)$ in the indicated representatives and $Q_j$ is the indicator of $1-j,3-j,\ldots,j-1$. Indeed the second difference of $P_j$ has coefficients $1,-2,1$ at $-j,0,j$, and $Q_j(t+1)-Q_j(t-1)$ is $\delta_{-j}-\delta_j$. These are exactly the sum and difference recurrences for the two sets of line equations. The homogeneous solutions are constants since $N$ is odd. Thus the two missing centers require equality of the two right-hand sides between $i=s$ and $s+1$, and their vanishing determines $u_0,v_0$.

For $j=m$ the adjacent differences of both $P_m,Q_m$ are nonzero and equal to $\pm1$ except at $i=m$, where both are zero. Hence for zero readings every sector is injective except $s=m$: the two extra coefficients at center zero are either absent (if $s=-1,0$), forced to zero by the difference equations, or both free (if $s=m$). In that last sector the constants vanish, and at $r=m-1$ the entries $A_r,B_r$ are precisely the negatives of the two free coefficients since both kernels have value one there.

The six scalar difference equations in sectors $s=-1,0,m$ annihilate the reading map; the extras are absent or have zero difference. They give a basis of its cokernel dual. Indeed for each such $s$, a read position of offset $\pm m$ and center $r\ne0,s,s+1$ with $s-r\ne m$ contributes two independent vectors as its sign varies, by the difference formulas; such an $r$ exists since $N\ge7$. Sectors use disjoint scalar readings. The codimension is six by the dimension count and nullity two.

### First perturbation

From the two base positions at $r=m-1,l=\pm1$, increase the smaller coordinate ($p$ or $q$ respectively) by one. The resulting two **read** positions have center $-1$ and offsets $\mp m$. In each of these two arms add $\epsilon$ times the original base reading. This is rank one because only one factor changes. The kernel in sector $m$ maps to sector zero because the total frequency increases by one. Its two base entries were independent, and the two response vectors at center $-1$ are independent in the sector-zero cokernel. Thus the derivative maps the two-dimensional kernel isomorphically onto those two cokernel coordinates. Consequently for generic nonzero $\epsilon$ the core reading is injective and the four remaining cokernel coordinates tend, in a suitable choice of basis, to the difference equations of sectors $m,-1$.

For clarity, choose a complement to the original kernel and keep the images of that complement, adjoining the images of its two kernel basis vectors **divided by $\epsilon$**. At zero these columns are independent and account for the sector-zero derivative directions; they span a regular family with the same image off zero. This proves both assertions without an assumption about a singular witness.

## 3. The mixed strip, retaining at most four degrees of freedom

Put $M=Sn(d-1)$ and $\delta=M\bmod d$ in $[0,d-1]$. If $\delta=0$ or $\delta>4$, then
\[
 \left\lceil\frac{dt_0-4+M}{d}\right\rceil=t_0+\left\lceil M/d\right\rceil .
\]
Kill the core first and then use the prior optimal mixed-strip theorem. Otherwise the budget is $t_0+\lfloor M/d\rfloor$. We show how to achieve that smaller count. Choose the $z_i$ of the ordinary groups so every $d$ among the full $n$ marks are independent, possible by the special group's independence and openness.

Split the $S$ rows into groups of $d$ and one remainder $1\le s_0<d$. The full groups have integral cost and can be killed by the prior strip construction (or the construction below with no partial slot). When the core is zero, the remainder will have a $\delta$-dimensional kernel after $s_0n-\lceil s_0n/d\rceil$ evaluations. Put $l_0=\lceil s_0 n/d\rceil\le n$. Take $l_0$ full-spark vectors $u_i$ in $\mathbb C^{s_0}$ with no zero entries. Take $v_i\in\mathbb C^n$ with supports of size $d$ except the last of size $d-\delta$, so every marked position is in exactly $s_0$ supports. The last support can be **any prescribed** such subset of the special group. Indeed list all $n$ positions starting with that subset, repeat the list $s_0$ times and cut off the short support first, then consecutive packets of size $d$.

The $v_i$ may be chosen independent with nonzero entries on the stated supports. For any subset of at most $d$ vectors with at least one full support, the union has size at least $d$; the short singleton has positive size. For more than $d$ vectors their total incidences are at least $jd-\delta\ge js_0$ for $j$ vectors. Hence Hall gives a matching, and the corresponding determinant is not identically zero in independent support coefficients. Complete to a basis $v_1,\ldots,v_n$. Pair each dual vector to $v_i$ with a basis of $u_i^\perp$ for $i\le l_0$ and the full coordinate basis otherwise. These are strip evaluations with the claimed count. Surviving scalar matrices are in the span of $u_i v_i^t$. Thus a surviving strip is $\sum u_i v_i^t\lambda_i$ with $\lambda_i\in(\mathbb C^d)^*$. Column annihilation separates the active $u_i$'s in that column and gives $\lambda_i(z_j)=0$ on the support of $v_i$. All but the last are zero. Write the surviving strip as $uv^t\lambda$ with $\lambda$ in the $\delta$-dimensional annihilator of the last support.

We impose two further harmless choices:

* The four coordinates of $\lambda$ with frequencies $1,-3,-4,2$ determine it. These are distinct elements of $K$ for $N\ge7$. Choose any $\delta$ of them and delete those columns from the special mark matrix. The remaining $d-\delta$ columns have full rank, so choose a nonsingular row submatrix as the last support. This proves the required determination.
* Every special-group Fourier vector used to read the marked part of the strip pairs nontrivially with $v$. These are finitely many nonzero linear forms in the last support entries, and their simultaneous nonvanishing is compatible with the preceding matching determinant.

The strip equations have maximal row rank on the strips since their remaining kernel dimension is precisely $\delta$. Their possible terms on the special core are not discarded. With the injective perturbed core readings and no strip terms in those readings yet, the full kernel is exactly this strip kernel, and the cokernel is canonically the core-reading cokernel since the strip equations are surjective on the strip variables.

## 4. Four independent responses with genuine rank-one perturbations

Select a single unmarked coordinate in the remainder, on whichever axis it lies. For each read position we can vary its factor on that axis by adding a multiple of this coordinate. This changes the reading of $uv^t\lambda$ by a freely prescribable scalar times $\lambda$, since the other factor is Fourier on the special group and the two nonvanishing conditions above hold. The scalar is independent from arm to arm. We first check the induced map to the **limiting** four-dimensional cokernel, i.e. the two differences each at $s=m,-1$.

Use read positions of offset $+m$ or $-m$ at centers $-1,m+1,1,m-1$. For a scalar times $\lambda$ introduced at center $r$, the component in sector $s$ is its coordinate of frequency $2(s-r)$. The table records the only relevant frequencies; a dash denotes a missing center.
 
| center | $s=m$ | $s=-1$ |
|---|---|---|
| $-1$ | $1$ | — |
| $m+1$ | — | $-3$ |
| $1$ | $-3$ | $-4$ |
| $m-1$ | $2$ | $1$ |

In each non-missing entry the two offset signs give independent two-component response vectors: the difference formulas have first coordinate independent of sign and second coordinate changing sign, neither zero because $s-r\ne m$. Use one position at each center. Choose signs at $-1,m-1$ so their responses in sector $m$ are independent; choose signs at $m+1,1$ so their responses in sector $-1$ are independent. The resulting four-by-four determinant on the four displayed frequencies is a polynomial in the four independently chosen arm multipliers. The monomial using each multiplier once has nonzero coefficient: frequency $2$ must use center $m-1$ and frequency $-4$ must use center $1$; then $1$ must use $-1$ and $-3$ must use $m+1$. The coefficient is up to sign the product of the two specified determinants. Hence some choice gives full rank, and in particular injectivity on the allowed $\lambda$.

Fix those multipliers. The calculation persists at a sufficiently general nonzero first perturbation parameter $\epsilon$: the four obstruction coordinates can be chosen regularly as proved in Section 2, and the marked factors remain nonvanishing there. Use a **second** parameter $\eta$ multiplying the new unmarked components on the selected arms. For fixed $\epsilon$ the induced derivative on the kernel to the cokernel is injective, hence the combined map is injective for generic $\eta$. Indeed, keep images of a complement of the kernel and divide the images of the kernel basis by $\eta$; the columns are independent at zero. Both perturbations vary actual rank-one factors. No derivative or independently assigned covector is counted as a tangent arm.

This proves the local theorem, and the gluing at the start supplies the claimed H3 family. In that family $S=(T-1)d-2$ gives $\delta=4$, so omitting the coupled rounding argument would not suffice.

## Verification scope and remaining problem

The companion Python/NumPy regression constructs the literal special-core and one-sided strip matrices, not just the difference equations. For $d=5,7,9$ and all four positive remainders $\delta\le4$, the twelve tests over the indicated prime fields gave nullities $\delta+2,\delta,0$ before perturbation, after the first and after both. The largest final matrix had $1476$ rows and $1474$ columns. The tests are not assumptions of the proof. No general claim for other residues, $n>\min(A,B)$, or globally incompatible integer splits follows. In particular no unconditional proof for arbitrary $c$ or official submission is asserted.

