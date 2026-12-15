# Rectangular H3: matching deletions followed by a transverse graph section

**Scope.** Paper proof for actual complex tangent spaces. Not a proof of H3 in all formats; no Lean or official-checker claim. The main improvement is an optimal local theorem with no residue condition on the number of marks and at most two spare coordinates on each of the other axes. The estimates below deliberately do not optimize small constants.

## 1. Statement

Let $h\ge22$, $K\ge h$, $\delta=h\bmod 2$. Suppose $A,B\ge K+2\delta$. A block of format $A\times B\times h$ with $K$ full tangent points and $t$ other genuine third arms spans for some factors if and only if
$$
 ht\ \ge\ hAB-K(A+B+h-2).
$$
Indeed counting dimensions is necessary. Normalize the $K$ marked pairs to diagonal tensors and use third labels $\lambda_i\in H^*$, $H=\mathbb C^h$. The dual array $G$ is $H$-valued, has zero marked diagonal, and each entry is annihilated by the labels of its marked row and marked column. A third arm is one equation $G(x,y)=0$ for an actual pair $(x,y)$. Write a *saving* of $b$ on $N$ still allowed cells to mean killing them by $N-b$ such evaluations, as compared with reading the individual coordinates. We need total saving $\lfloor K(A+B-2)/h\rfloor$ on the $AB-K$ cells.

The new step is to remove a few complete rectangles of cells at the dimension bound, leaving an irregular graph with both enough room for a general linear section and no high-degree label. See the previous matching approach
[segre-matching-core](../segre-matching-core/PROOF.md) and exact strips and cross-rectangles
[odd-cross-and-optimal-mixed](../../2026-12-14/odd-cross-and-optimal-mixed/PROOF.md). The proof uses freely chosen general labels, not a more restrictive designated donor network.

## 2. Two linear-algebra tools

**Graph section.** Let a connected bipartite graph of allowed cells have $v$ vertices (rows and columns) and $N$ edges. Outside its cells all entries have already vanished, or the evaluation coordinates in question are supported on a rectangle meeting no other unknown cells. For $0\le b\le v-2$, any nonempty Zariski open condition on a scalar $b$-plane in the edge space can be met by the common kernel of $N-b$ actual evaluations. Indeed, rank-one vectors projected onto edges span the space, by coordinate vectors. At a parametrization with all entries of both factors nonzero the derivative has kernel dimension one: the logarithmic variations satisfy $u_i+v_j=0$ on every edge and the graph is connected. Its image thus has dimension $v-1$ and contains the product itself. Take $N-b$ general products. They are independent and for each product its tangent image together with the other $N-b-1$ products spans the whole space: for fixed first product use spanning in the quotient by its tangent image, then intersect the finitely many nonempty opens. Thus the derivative of the map to their span in the Grassmannian is onto, since one basis product at a time can vary arbitrarily modulo the span. The image is dense (complex submersion at this point). Passing to the annihilator gives the assertion. Only the elementary differential criterion and connectedness are needed.

**Transversality on the remaining graph.** Each edge carries one or two labels, distinct in the two-label case, with each ordered pair used at most once. Let $T$ be the total number of incidences (count labels separately on a doubly marked edge). Assume $K>h$, $T\ge hb$, $b\ge K+1$, maximum label degree at most $b$, and every subset of at least $K-h+1$ labels touches at least $b$ distinct edges. Then for general labels and a general scalar $b$-plane $W$ in the edge space, no nonzero admissible $G$ lies in $W\otimes H$.

Take full-spark labels, an open condition. If all entries are collinear in $H$, at least $K-h+1$ labels restrict nontrivially to that line. The scalar slice therefore vanishes on at least $b$ edges. A general $W$ avoids every such coordinate subspace, of which there are finitely many. This argument is separate: the proportionality class estimate below is not valid in rank one.

Otherwise let $P\subset H$ be the entry span, $p=\dim P\ge2$, $q=h-p$. Stratify by the zero set of labels on $P$ of size $z\le q$ and the proportionality classes of nonzero restrictions of sizes $d_i$; put $u=\sum_i(d_i-1)$. Relative to the dimension of unrestricted labels, the parameter dimension of $(P,\lambda)$ is at most
$$p(q-z)-(p-1)u.$$
Indeed for fixed $P$ each restriction is a free $p$-vector. A zero costs $p$, and a class of $d_i$ nonzero vectors on the same line costs $(p-1)(d_i-1)$. The labels of any such class together with the zero labels lie in a $(q+1)$-space in $H^*$. Since $q+1<h$, full spark gives $d_i\le q-z+1$.

On restricting entries to $P$ we lose at most $zb+\sum_i d_i(d_i-1)$ conditions, by the degree bound and the ordered-pair bound. The projective array then contributes dimension at most $Np-T+zb+\sum_i d_i(d_i-1)-1$. Asking $W$ to contain its $p$-dimensional scalar slice space costs $p(N-b)$ (or is impossible for $p>b$). The relative bad incidence dimension is therefore at most
$$
 -1-(b-p)(q-z)+\sum_i(d_i-p+1)(d_i-1)
 \ \le\ -1-(q-z)\big[b-p-\max(0,K-z-p+1)\big]\ \le -1.
$$
Here we keep positive terms only, using $d_i-1\le q-z$ and $\sum_i\max(0,d_i-p+1)\le\max(0,K-z-p+1)$. This proves the assertion, with generic labels justified jointly with the general plane. The good condition is open by a rank minor.

## 3. Base block $h<K<2h$

Write $h=2f+\delta$, $K=h+D$, $S=A+B-2K$. Kill all unmarked-by-unmarked cells individually first. Keep the marked square and $s$ extra rows and columns combined, where
$$s=s_0+\big((S-s_0)\bmod (h/\gcd(h,K))\big).$$
The minimum $s_0$ below is either $2\delta$ or $4\delta$, with half reserved in each direction. This is possible by the hypotheses. Any further retained rows/columns may be selected in either direction. We treat the remaining $S-s$ rows and columns separately in §4.

In the kept graph write $L=2K-2+s,\ F=\lfloor DL/h\rfloor$. There are $2K+s$ vertices; each label originally has degree $L$. We delete rectangles with total saving $W_0'$ (written $w$ below), each consuming exactly $h$ incidences per unit saved. Thus the residual graph will need saving
$$b=\lfloor KL/h\rfloor-w=L+F-w.$$
We arrange $b\le L$ and all transversality hypotheses, so the graph section realizes these savings.

Every deleted rectangle has one side of length $f+\delta$ with $f$ marked endpoints and $\delta$ unmarked ones, and a long side of length $a\ge f+\delta$ with all labels marked, disjoint from the short-side labels. Split its cells into $a$ cyclic matchings: for each shift, the short-side index $j$ is matched to $j+\mathrm{shift}\pmod a$. Each matching uses $h$ different labels. In the scalar plane spanned by their indicators an admissible array is constant on each matching, hence zero by full spark. The same holds for a general plane of this dimension by openness; the graph section applies since $a\le a+f+\delta-2$. Thus each rectangle saves its long length. Disjoint rectangles have independent supported evaluations. Arrows below denote row set to column set.

### Low excess: $1\le D\le f$

Use $s_0=2\delta$. Split the labels into $I,J$ of sizes $g=K-f$ and $f$. Remove $I\to J$ with the extra reserved column adjoined to $J$ if odd. This saves $g$. If $F\le g$, stop. Otherwise remove $J\to V$, adjoining the reserved row to $J$ if odd, with $V\subset I$ of size
$$\ell=\max(f+\delta,F-g).$$
Indeed $L<3h+2D$ and $F<4D\le h+2D\le2g$. The second case requires $D\ge2$, so $\ell\le g-1$. Savings satisfy $0\le w-F\le f+\delta$: in the first case use $F\ge D$; in the second this follows from the choice of $\ell$.

All labels lost at least $f+\delta$ incidences. Thus maximum remaining degree is at most $L-f-\delta\le b$, and $b\ge K+1$. Within each group the off-diagonal square is connected, and $J$ still reaches a column of $I$ outside $V$ (take $V$ empty if no second removal). The extra vertices remain incident. For the rank-one condition of §2, every label lost at most $w$ incidences, so one surviving label touches at least $L-w$ cells. Each of $D$ other surviving labels has at least $f-2$ distinct new cells in its own group's column, omitting the diagonal and the first label's row. Together these contribute at least $4D\ge F$. Hence at least $b$ cells are touched.

### High excess: $f<D<h$

Use $s_0=4\delta$. Split labels into $I,J,M$ of sizes $g=D+\delta,f,f$. Remove
$$ (I\cup J)\to M,\qquad (I\cup M)\to J $$
with a distinct reserved extra column on each short side if odd. Initial savings $w_0=2f+2g$. Optionally remove $J\to I'$ and $M\to I''$, adjoining a distinct reserved row to each short side if odd; each chosen target is a proper subset of $I$ of size in $[f+\delta,g-1]$. The sets $I',I''$ may overlap as the row supports are disjoint.

We have $3D\le F\le2f+4g-2$. For the lower bound $L\ge3h$. For the upper use $L\le3h+2D-3+4\delta$ and
$$
 h(2f+4g-2)-D(3h+2D-3+4\delta)
 =(h-D)(h+2D)+(3\delta-2)h+(3-4\delta)D>0.
$$
Indeed $h-D\ge1$ and $D>h/2$. Choose the smallest attainable $w\ge F$. This is possible by the upper bound, and $w-F\le2f$ as $w_0-3D\le f+2$ and incremental gaps are at most $f+\delta$ (one can move from no optional rectangle to one of minimum size, increase it to maximum, then do the same with the other).

All labels lost at least $2f$ incidences. Thus maximum remaining degree is at most $L-2f\le b$ and $b\ge K+1$. The three off-diagonal squares remain connected to each other through $J\to I\setminus I'$ and $M\to I\setminus I''$; all extras still have neighbors. At least $D+1\ge f+1$ surviving labels touch at least $(f+1)(f-1)$ cells inside their own group's columns. This is at least $L$, since $L\le 10f+4$ and $f\ge11$. This proves the rank-one condition as well.

In both cases the incidence total on the remaining graph is $KL-hw\ge hb$. Thus §2 applies. The same general labels can be used throughout: the finitely many rank conditions are nonempty opens in the same irreducible space of labels and independently chosen evaluations.

## 4. Completion and use

The additional $S-s$ rows and columns combine into one strip after transposition: an evaluation takes the same marked coordinate vector on both axes, with the corresponding two pieces of the strip row vector on the unmarked axes. The extra cross terms lie in the already killed marked core and unmarked corner. The optimal mixed strip lemma in [odd-cross-and-optimal-mixed](../../2026-12-14/odd-cross-and-optimal-mixed/PROOF.md) saves $\lfloor K(S-s)/h\rfloor$, with no rounding loss since $h\mid K(S-s)$. This completes the base block with the exact claimed cost.

For $K=h$ the ordinary diagonal $h$-square costs $(h-1)(h-2)$ evaluations: on choosing the labels to be a basis, each scalar coordinate is supported on the off-diagonal square omitting its own row and column. A common generic set of evaluations is injective on all these coordinate spaces at once, since each separately has an obvious coordinate basis. Add strips and corner as above. For arbitrary $K\ge2h$ write $K=K_0+jh$ with $h\le K_0<2h$. Keep the original spare coordinates with the base $K_0$ block and append $j$ ordinary $h$-squares. Every ordered cross between an ordinary square and any other marked group of size $d$ costs exactly $d(h-2)$ by the cited even/odd cross theorem (here $d\ge h$). Each cross with unmarked rows or columns costs $h-1$ per unmarked coordinate by the strip theorem. These components use only integer multiples of $h$ scalar conditions, so rounding occurs only once in the base block. As usual the finitely many nonempty open conditions on all labels hold simultaneously. This proves §1.

For the original H3 quantifiers, split a tensor axis $C$ into widths $h_i$ and use $K_i$ marks in each, $h_i\ge22,\ K_i\ge h_i,\ A,B\ge K_i+2(h_i\bmod 2)$. If $\sum K_i\le r$ and $K_i(A+B-2)\ge h_i(AB-r)$, then each block has enough external arms from the other marks. Extra points can have zero third factor. Each local minor is nonzero on the same irreducible space of all shared pairs and the block-specific third factors, so the product of minors is nonzero. Arbitrary third variations are independent across blocks. A full Jacobian minor of degree at most $2ABC$ yields integer factors in $\{0,\ldots,2ABC\}$ by repeated root counting, before the universal tensor. This is a sufficient block construction, not an assertion that every critical format admits such a partition.
