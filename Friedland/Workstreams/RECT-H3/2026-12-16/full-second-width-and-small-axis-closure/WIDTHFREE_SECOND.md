# The split scalar reserve and a width-free theorem through E = 2b

**M+C.** In strict H3 the genuine generic critical tangent rank is $abc$, and the bounded integer witness exists, whenever
$$
                       a\ge7,\qquad E\le2b .
$$
There is no lower bound on $b$ beyond $b\ge a$ and no restriction on any contact rank, critical slack or canonical budget. The new geometric construction and the exact finite part are separated below.

Use $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $r=\lceil abc/(L+c)\rceil$, $E=ab-r$, $f=E-L$, $Q=E/L$. All references here are under Friedland/Workstreams/RECT-H3 at f70b09a79db95ca44c55c0a1eed4457b3b448250. Inputs: 2026-12-16/half-anchor-width-free/{PROOF,CHARGED_SCHUBERT}.md, 2026-12-16/half-billion-and-middle-strips/FOLDED_CROSSES.md §§3–4 and the genuine contact inputs therein, the short/diagonal cases and $f\le9$, and 2026-12-15/normal-eight-nine-and-coupled-cauchy-modules/AXIS_SUM.md. No other prior sieve is needed. We work over $\mathbb C$ except in the specified exact checks.

## 1. The incidence being tested

After those closed cases take $c>L$, $3b/2<E\le2b$, $f\ge10$ and $L<f^2-2f$. In particular $c>E$ since $c/L>a/(E/b+1/b)-1\ge 7/(2+1/7)-1>2$. Let $3\le k\le a$. Fix $k$ selected pair products $e_i\otimes y_i$ and complete each list to a basis of the respective factors $X,Y$. Let $\mathcal D$ be the sum of their pair tangent domains modulo these $k$ radials. Its basis consists of the cells in the first $k$ rows or first $k$ columns except the selected diagonal. The $i$th domain $\mathcal D_i$ consists of row $i$ and column $i$ except the diagonal. A crossed cell $(i,j)$, $i\ne j\le k$, is one joint variable in both domains.

We seek dominance onto linear maps $\mathcal D\to V$, $\dim V=E$, of the actual radial quotient by $r$ independent products including the $k$ marks, allowing postcomposition by $\mathrm{GL}(V)$ and precomposition by any automorphism of $\mathcal D$ preserving every $\mathcal D_i$ and fixing the crossed cells pointwise. It suffices that the realized records be dense, by the dominance argument of FOLDED_CROSSES §2.3 on the irreducible open of independent products and independent lists of selected marks.

### 1.1. No incidence penalty for shared crosses in this range

With the proper-support notation of CHARGED_SCHUBERT §1, put $P\subset V^*$, $p=\dim P$, $s=\dim(P\cap K_i)$, $w=p-s$, $K_i=T_i^\perp$ for the projected tangent $T_i$, $\nu>0$ the actual corank. The conditions necessary for a generic defect, once this dominance holds, include
$$
\begin{split}
  1\le w<L,\qquad 1\le s\le f,\qquad
             (c-w)s&\ge(r-E-(c-L))w+1,\\
 k(L-w)s+\max(0,1+rw-cp)&\le (E-p)p.                         \tag{1}
\end{split}
$$
The first line is the genuine movement bound (FOLDED_CROSSES (4) before dropping the positive corank). For the second, two distinct selected domains span dimension $2(L-1)\ge E$, so the images of any two together fill $V$ for a general record. This is also true directly for generic pair quotients: the other $r-2$ products span the projected $(a-2)\times(b-2)$ space since $E\le 2(L-1)$. Thus any two of the $s$-planes in $P\cap K_i$ meet trivially. For fixed $P$ and these planes, each cell in one domain costs $s$ linear conditions and each crossed cell costs the full $2s$. The total codimension is therefore $kLs$; the parameter cost is $p(E-p)+ks(p-s)$. The generic fibre dimension over records is at most $p(E-p)-k(L-w)s$ or the incidence is not dominant. This bound transfers to the genuine generic quotient by dominance and invariance under the allowed groups. Varying only the Gale data as in CHARGED_SCHUBERT §1 moves the support in this same fibre in at least $\nu+rw-cp$ dimensions, proving (1). In particular no assumption of independently sampled actual tangent planes is needed.

The scalar deduction in CHARGED_SCHUBERT §1 now applies verbatim, giving
$$
      k<\max\left(\frac{Q^2}{Q-1},\ Q+\frac1{\alpha(Q-1)}\right),
           \qquad \alpha=1-L/c .                             \tag{2}
$$
The strict inequality matters. We use (2) or the stronger full integer test (1).

## 2. The common core

In §§2–4 only, the letter $p$ denotes the **number of base rows**, not the support dimension in §1.

Let $Y_s$ be the span of the first $k$ second-axis marks and $Y_0$ a complement of dimension $b_0=b-k$. Choose $k\le p\le a$, using the first $p$ rows as base and the remaining $a-p$ as spare. Let $t$ be a nonnegative integer such that
$$
        b_0<E'=E-t\le 2b_0,\qquad
        V=V'\oplus D_s,\quad \dim V'=E',\quad \dim D_s=t .
$$
We use core maps $F_i:Y_0\to V'$ on the base rows, whose joint kernel as a map of $\mathbb C^p\otimes Y_0$ will have a product basis. The remaining prescribed cells are the scalar reserve $X\otimes Y_s$, with the quotient there denoted by $(C,\psi)$ in $V'\oplus D_s$, zero on the $k$ marked diagonals.

For $0\le t\le a+k-2$, we can take $\psi$ and $C$ arbitrary general subject to these zeros, and prescribe general $b_0$-plane images in $V'$ for the first $k$ core rows. Indeed a general map on $\mathcal D$ projects onto $D_s$ on the scalar part of each $\mathcal D_i$, of dimension $a+k-2\ge t$. By subtracting scalar directions within each $\mathcal D_i$ from its private core cells we can kill the $D_s$ component of the core, using one joint automorphism fixing all scalar directions. Then the separate choices of bases on the private core cells suffice. Equivalently the space of normalized maps times the allowed groups dominates the initial record space, so dense normalized choices suffice.

Write $V'=V_0\oplus D_0$, with $V_0$ a general first plane, $\dim V_0=b_0$, and $\dim D_0=d=E'-b_0\in[1,b_0]$. Take $F_2$ an isomorphism onto a general second plane, with projection $P:Y_0\to D_0$ onto. Choose $F_1:Y_0\to V_0$ an isomorphism agreeing with $F_2$ on $\ker P$, and identify $V_0$ with $Y_0$ by $F_1$. Then
$$
                 F_1=(I,0),\qquad F_i=(A_i,P)\quad(2\le i\le p)
$$
with $A_i$ arbitrary general endomorphisms for $i\ge3$. Even for fixed $P$, their images are general planes: any plane projecting onto $D_0$ admits a parametrization with that projection. The first two rows span $V'$ with kernel the products $(e_2-e_1)\otimes v$ for a basis of $\ker P$. For $i\ge3$ use a simple-spectrum eigenbasis $(A_i-A_2)v=\lambda v$, with products $(e_i-e_2-\lambda e_1)\otimes v$. Private row coordinates prove independence and these products exhaust the core kernel. Simultaneous simple spectrum is a nonempty open over fixed $A_2$.

## 3. Scalar reserve with spare rows

Suppose $p<a$ and
$$
 0\le t\le p+k-1,\qquad T=\lfloor b_0/2\rfloor\ge k,\qquad
                    (a-p)T\ge (a-1)k-t .                    \tag{S}
$$

### 3.1. Scalar products

For each spare row $j>p$, the kernel of general $\psi$ restricted to the base and that row is spanned by the $k$ selected products and by products $x\otimes y$ with $x_j=1$.

Here is a proof with the marked points retained. Set $N=p+k-1$, the dimension of $\mathbb P^p\times\mathbb P^{k-1}$. Identify the two factors with polynomials of degrees at most $p$ and $k-1$. Take $N$ distinct nodes and first use all $N$ functionals $x(\xi)y(\xi)$. These functionals are independent by interpolation of products spanning all monomials through degree $N$. Partition the nodes into $I,J$ of sizes $p,k-1$. Take the product with first polynomial vanishing on $I$ and second on $J$, and all $p(k-1)$ products obtained by a single swap. These form a basis of the kernel: evaluation of the two factors separately on $I\times J$ detects each swapped product in its own unique coordinate; the original nonzero product has all these coordinates zero. All are transverse zeros on the Segre variety: at each node just one factor vanishes and the evaluations at the zeros of each factor are independent. The original and $k-1$ swaps involving distinct nodes on each side give $k$ products with independent lists of factors, so a change of bases puts them at the required diagonal marks.

For $t<N$ retain just $t$ equations. Add $N-t$ more products by changing one unused root at a time in the original factorization to a fresh root. These products have independent images in the discarded slots, and remain transverse for the retained equations. Thus for every $t\le N$ a basis of transverse products containing the marks exists for one system. It exists for general systems killing the same marks: the non-marked transverse points persist under small perturbations by the implicit function theorem, independence is open, and the existence condition is constructible. The fixed marks need not be moved.

For general such systems the non-marked basis products may be taken with $x_j\ne0$. Indeed the only products in the marked linear span are the marks themselves. Each non-marked point in $x_j=0$ thus imposes $t$ independent linear conditions on the permitted systems. The dimension of that non-marked zero locus for a general system is at most $N-1-t$ (empty if negative). A transverse non-marked zero has local dimension $N-t$ and hence can be moved off the hyperplane while retaining independence. Rescale the first factor. This proves the claim, simultaneously for the finitely many rows by intersecting generic opens. The marks themselves are deliberately retained even when $t=N$.

The common scalar kernel $K_0$ on the base has dimension $pk-t$ (the maps on the unmarked base cells are general and $pk-k\ge t$ here). Each restricted kernel $K_j$ maps onto the $k$ directions in row $j$, with kernel $K_0$. First take the marks and $k$ products with $x_j=1$ for each spare whose projections give a basis on that row. Add a further $(p-1)k-t$ products greedily: until the whole common kernel is accounted for, every $K_j$ has a vector outside the current span, so its spanning products suffice. Since $T\ge k$ and (S) holds, never exceed $T$ products per spare. This gives a basis of the full scalar kernel: its size is $ak-t$, counting the marks only once. Each of the $(a-1)k-t$ products besides the marks has first factor $x=e_j+x_0$ with $x_0$ on the base.

### 3.2. Lifting all prescriptions at once

For each such product take two free core slots $v_1,v_2\in Y_0$ on its spare row $j$. Choose a common scalar $\lambda$ so that for each product
$$
 (v_1,v_2)\longmapsto (F_{x_0}+\lambda F_1)v_1+
                       (F_{x_0}+\lambda F_2)v_2,
 \qquad F_{x_0}=\sum_{i\le p}x_iF_i
$$
is onto $V'$. The leading coefficient test uses $F_1,F_2$ jointly onto. Prescribe the displayed sum to equal $C(x\otimes y)$. These values are independently free for $C$ killing the marks, because the chosen scalar products modulo the marks are independent. The slot prescription is therefore dominant jointly, and remains so after asking the slots within each spare row to be linearly independent, a nonempty open by (S). This argument varies the slots **before** fixing the general values of $C$.

Define the spare core map $G_jv_i=\lambda F_i v_i$ on each of its assigned slots, and zero on a basis completion. The new core products $(e_j-\lambda e_i)\otimes v_i$ and the zero-slot coordinate products account for every kernel increment by projection onto row $j$. Each scalar product now lifts to the genuine kernel product $x\otimes(y-v_1-v_2)$. Together with the diagonal marks and core products they are independent by scalar projection and total $ab-E$ in number. The quotient is onto since the core spans $V'$ and $\psi$ spans $D_s$. This proves dominance under (S).

## 4. No spare row

There is a second sufficient condition for dominance, taking $p=a$. Put $s_0=2b_0-E'$. Besides $0\le t\le a+k-2$ and $b_0<E'\le2b_0$, require
$$
        (a-1)k-t\le b_0,\qquad (a-2)s_0\ge b_0 .             \tag{3}
$$

The scalar interpolation proof of §3.1 now uses the entire $a\times k$ domain ($p$ in that interpolation proof replaced by $a-1$). The $k$ independent marked lists still exist since $a-1\ge k-1$. Besides the diagonal marks, we may choose a scalar kernel basis of products with **all** first coordinates nonzero and $\mu_x=\sum_{i\ge2}x_i\ne0$: avoid this finite list of hyperplanes by the same non-marked dimension argument. There are $(a-1)k-t$ such products.

Fix general core image planes $U_i$ for all $a$ rows in §2. For $i\ge3$, maps $F_i=(A_i,P)$ with values in $U_i$ form an affine family with difference space $\operatorname{Hom}(Y_0,S_i)$ for $S_i=U_i\cap V_0$. Here the $S_i$ are general independent choices of $s_0$-planes in $V_0$, by the transitive action of $\mathrm{GL}(V_0)$ fixing the projection. Thus $\sum_{i=3}^a S_i=V_0$ by (3). First allow the entire affine families, without imposing injectivity.

For each non-marked scalar basis product $x\otimes y$ take a private vector $v_{xy}\in Y_0$; require the list independent, a nonempty open by (3). The values $F_xv_{xy}$, $F_x=\sum_i x_iF_i$, can be prescribed generically and jointly. Their $D_0$ components $\mu_xPv_{xy}$ are general since $P$ is onto and independence is open. For each fixed independent list, varying the $A_i$ for $i\ge3$ permits arbitrary and independent $V_0$ components, by the sum of the $S_i$ and the nonzero coefficients. This proves dominance of the prescription jointly with the planes $U_i$. Injectivity and simple spectrum are nonempty open conditions on the irreducible affine bundle over general planes, by §2 (unrestricted $A_i$ already give dense planes). Imposing them preserves dominance. With $C(x\otimes y)=F_xv_{xy}$, the products $x\otimes(y-v_{xy})$ together with the marks supply the entire scalar increment, independent modulo the core.

In §§3–4 the scalar kernel basis can be chosen for each general $\psi$ before the choice of the core. For each such basis the argument gives dense normalized records in all the other components, so their total image is dense. The construction does not assume independent free choices after the final maps have been fixed.

## 5. All widths from 350 (M)

Put $x=E/b\in(3/2,2]$, $\rho=L/b$, and assume $b\ge350$. We use §3 throughout, with $p=k+1$ and $t=2k$; then $b_0<E'\le2b_0$ in the cases below.

* For $7\le a\le10$, use $k=5$. Here $\rho\le1+8/350$, so $u=Q-1>.466$. The first term of (2) is $(1+u)^2/u<4.62$ by monotonicity on $0<u<1$. If $x\le1.65$, the critical floor bound $c/L>a/(x+1/b)-1$ gives $\alpha>.69$, and the second term is below $1.65+1/(.466\cdot.69)<5$. Otherwise $u>.61,\ \alpha>.599$, giving $2+1/(.61\cdot.599)<5$.
* For $a\ge11,\ b\ge4a$, use $k=9$. Here $u>.2,\ \alpha>.77$. The two terms are less than or equal to $7.2$ and $2+1/(.2\cdot.77)<9$ respectively.

In these two cases the slot inequalities are immediate at the smallest allowed $a$ and $b=350$, and their margins increase in either variable. For $b<4a$ we have $a\ge88$, $\alpha>.97$. Use $k=\lceil2\sqrt b\rceil$. Since $f>\sqrt L$ gives $1/u<\sqrt{2b}$, the maximum in (2) is less than $3+1.04\sqrt{2b}<2\sqrt b$ for $b\ge350$. Also $k<.11b,\ k+1<.115b$, so $a-p>.54a$, $\lfloor b_0/2\rfloor>.44b$, proving the slot inequalities. In all cases (2) is contradicted.

## 6. Bounded widths, without probabilistic extrapolation (C)

Use second.py with NumPy and assertions enabled. For $7\le a\le b<350$, $3b/2<E\le2b$, remove the archived $f\le9$ and $L\ge f^2-2f$ ranges. The exact remaining critical intervals are
$$
 \max\left(L+1,\left\lfloor\frac{(r-1)L}{E+1}\right\rfloor+1\right)
 \ \le c\le\
 \min\left((a-1)(b-1)-1,\left\lfloor\frac{rL}{E}\right\rfloor\right).
$$
First use the ceiling of the maximum in (2) at the smallest $c$, which bounds the requirement over the interval. The function fit tries every integral $t$ allowed in §2 and either (3) or the spare construction with $p=\max(k,t-k+1)$. For successful fits the entire interval is excluded. Otherwise at each $c$ use (1): for each eligible $w,s$, take one more than the integer upper bound on $k$, then maximize, with zero meaning no candidate. Fit that count (at least three marks if needed). These are exact integer operations only.

For each remaining $(a,b,E)$ it suffices to give a witness at the largest uncovered $c$, since $r$ stays fixed and projecting the third factor surjectively maps a full tangent sum to a full tangent sum. Here are the precise certificates used.

### 6.1. A path of exact genuine Gale tests

Work in $\mathbf F_{1009}$ with ordered pair factors $X_i,Y_i$ generated from the seed in the replay, starting at index zero. The nullspace $W$ of the $r$ pair rows has dimension $E$. A conormal tensor with first $c$ third factors the coordinate basis has $c$ slices in $W$. Let $C(i)$ be the contractions on this basis of $W$ by $Y_i$ and $X_i$ (both arms). Thus slice $i<c$ belongs to the kernel of $C(i)$, whose computed basis $K_i$ has exactly $f$ columns. These are actual tensor equations, including radial vanishing on all $r$ pairs.

Assign slice $i$ the half-open interval $[if,(i+1)f)$. For $0\le j<\lceil cf/L\rceil$, the third vector of pair $c+j$ is the indicator of slices meeting $[jL,(j+1)L)$. The budget $cf\le(r-c)L$ allows these choices. Any further rows are unnecessary; they can take any nonzero third vectors because discarding equations only enlarges the kernel. The remaining system is that $C(c+j)$ kills the sum of its indicated slices, one such equation block per $j$.

Since $f<L$, each slice meets at most two consecutive blocks. On entering a block, represent the preceding solution space by an injective map to the sole partially used slice, or by the zero space when none crosses. Adjoin the fresh independent coordinates for every new slice in the block. The new equations have matrix $M=C(c+j)$ times the horizontal concatenation of the incoming map (if present) and the fresh $K_i$. Compute a basis $B$ of its nullspace. At an exact slice boundary require nullity zero. Otherwise the last slice is fresh, so its coefficients are precisely the last $f$ rows of $B$. Require that this submatrix have full column rank, and carry its product on the left by the last $K_i$ into the next block. This is again injective and parametrizes exactly the remaining solutions, by induction. An additional check of the expected intermediate nullity is a sufficient test, not a necessity. The terminal boundary gives zero. The proof uses the verified ranks, not the interval lengths alone.

The integer Gaussian elimination and matrix products in second.py reduce modulo 1009 after every product or elimination step. All lengths and entries here put signed 64-bit sums safely below overflow (even $350^2\cdot1009^2<2^{38}$). The seeds merely specify exact marked points, and only a completed successful elimination is used. A full rank minor modulo 1009 remains nonzero over characteristic zero for the lifted integer factors.

### 6.2. Replay result

The scalar first pass consisted of 4,599,698 nonempty $(a,b,E)$ intervals, of which 388 required the individual second pass. This left 921 triples in 349 nonempty groups. All 349 witnesses at the largest residual $c$ passed, with $a\le23,\ b\le44$ and seed at most 2; the sum of the verified compressed column counts was 639,084. See second.log for the explicit seeds, counts and ranks. These witnesses prove only their stated groups and not an extrapolation to larger widths.

Thus full critical tangent rank holds throughout the stated region by the geometric argument and the bounded replay. A nonzero determinant minor of the literal tangent matrix has integer coefficients and degree at most $2abc$, so successive univariate interpolation supplies the official witness on $\{0,\ldots,2abc\}$.

**O.** This theorem does not cover $E>2b$ or the residual portions of $a=5,6$. No unrestricted H3 or formal acceptance claim is made.
