# Unimodular core fans above the second seam

**M+C.** In strict rectangular H3 the genuine critical tangent sum is the full $abc$-space, with a bounded integer-grid witness, for every
$$
                9\le a\le24,\qquad b\ge600,\qquad c\ge2L-5.
$$
Here $L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r$. The finite calculation concerns 76 fixed auxiliary differential matrices with at most 319 columns, independent of $b,c$. The unbounded claim comes from a proof by direct sums and open conditions, not an extrapolation from formats.

Dependencies relative to Friedland/Workstreams/RECT-H3/2026-12-16 at e4a9da0519249347ba7059daf27d2121e06b2634:
- five-rows-and-third-width/{HIGHER,POLES}.md, especially HIGHER §§1–3 and POLES §§1–2;
- full-second-width-and-small-axis-closure/WIDTHFREE_SECOND.md §§1–3 (SECOND in those files);
- first-gap-and-widthfree-third/THIRD.md for $E\le3b$ and its summary of the scalar tests.

## 1. An arbitrary-width core by unimodular subdivision

For a row of the table take $k=h+2$. In $X=\mathbb C^p,\ Y=\mathbb C^B$ we claim that a quotient of dimension $H$ by $pB-H$ independent rank-one products realizes general ordered $B$-plane images of the first $k$ rows, allowing common quotient basis changes, whenever $H/B=h-1+\theta$ and $\theta$ is in the closed interval from the first to the last listed fraction.

| $h$ | $p$ | fractions |
|---:|---:|:---|
|4|9|$0,1/2,1$|
|5|12|$0,1/2,1$|
|6|14|$0,1/3,1/2,1$|
|7|17|$0,1/3,1/2,1$|
|8|20|$0,1/3,1/2,1$|
|8|19|$1/4,1/3,1/2,1$|

Indeed for neighboring fractions $i/n,j/m$ we have $nj-mi=1$. If they bracket $\theta$, then $(B,H)$ is a nonnegative integer combination of $(n,(h-1)n+i)$ and $(m,(h-1)m+j)$ by inversion of the determinant-one matrix. Split the columns accordingly into groups of the two types, each with its own quotient of the specified dimension, and use the direct sum. A group of width $n$ and dimension $H_s$ takes $pn-H_s$ general products supported there.

Here is the small differential test used for this construction. As in POLES §1, a cotangent annihilator of the map to the $k$ Grassmannians takes the form $\sum_\nu R_\nu\beta_\nu$, with $R_\nu=x_\nu\otimes y_\nu$ the kernel products. This follows by varying the quotient basis; the unselected rows of that sum vanish. Each selected row, as a map from the quotient to $Y$, annihilates its own row image. Varying the products gives that $\beta_\nu$ annihilates the quotient image of their individual affine tangent directions. The variations here are unrestricted, even though the point being tested was assembled in groups.

For a source group $(n,H_s)$ and target $(m,G)$ write $A$ for the matrix with rows $x_\nu\otimes y_\nu$ of the source, and $F$ for a quotient matrix of the target, i.e. a row basis of the nullspace of its product matrix. Write $\beta_\nu$ now for the target component of each source covector. The equations separate by ordered group pairs, exactly as in POLES §2, because the second coordinates of source products have disjoint group supports and the target is a direct sum. Explicitly:
$$
 \sum_\nu A_{\nu,(i,u)}\beta_\nu=0\ \ (i>k),\qquad
 \Big(\sum_\nu A_{\nu,(i,u)}\beta_\nu\Big)F(e_i\otimes e_j)=0\ \ (i\le k),
$$
for every source column $u$ and target column $j$. Also $\beta_\nu F(x_\nu\otimes e_j)=0$ for every $j$. Only for a group paired with itself add $\beta_\nu F(e_i\otimes y_\nu)=0$ for all $i$.

The companion script core_fans.mjs checks all these systems. With $J$ a row basis of the kernel of the transpose of the unselected part of $A$ (keep its columns with $i>k$), the covector matrix is $J^\mathsf{T}Z$ by the vector equations. We check that $J$ has $kn-H_s$ rows and the remaining scalar equations have full column rank on $Z$. We check independent source and target products and injectivity of each selected target row. For each edge both orders, repetitions of the same type in *distinct* groups, and the self test using identical products are included. Repeated identical tests between edges are done once.

**C.** Run Node.js with no packages: `node core_fans.mjs > out; cmp out core_fans.log`. Entries in each output line are $p,k,n,H_s,m,G$, same-group flag, seed, column and row counts and nullity. All 76 pass at seed 1 modulo the prime 1009. The seed gives the products exactly via successive multiplication by 48271 modulo 2147483647, reducing the resulting entries modulo 1009. All integer operations fit exactly below $2^{53}$ (even the unreduced generator multiplication is below $2^{47}$; the linear algebra uses reduced entries and dot products of length below 2000). The successful pivots give nonzero minors over characteristic zero by lifting these input integers and using the same nonsingular basis charts. Thus each separate rank condition is a nonempty open on the corresponding product lists over $\mathbb C$. For any fixed finite number of groups all such opens meet in their irreducible parameter space. This does not require reusing one chosen list at different groups. The differential is surjective there, proving the joint dominance claimed in the table.

## 2. Selection of the number of records

Take $E>3b$ by THIRD. Set
$$
 Q=E/L,\quad u=Q-1,\quad U=L/(c-L),\quad
 q=\lceil Q+\max(0,U-1)\rceil,\quad k=q+2,\quad B=b-k .
$$
We have $1.89<u\le7$, $U\le1+5/(L-5)<1.009$, and
$$
 Q\le ab/(3L-5),\qquad a/3-ab/(3L-5)\ge 16/L.
$$
The latter inequality follows from $a(3a-11)\ge144$. Thus $3\le q\le\lceil a/3\rceil\le8$ and $a\ge3q-2$. With $Y_*=E/B$ we have
$$
 q-1<Y_*=Q+Q(a+k-2)/B<q+1
$$
since the added term exceeds $6/L\ge\max(0,U-1)$ and is at most $8\cdot32/590$. Thus $h=\lceil E/B\rceil$ is $q$ or $q+1$, and $h\ge4$.

For HIGHER §2 small contacts we have $E\le(k+1)(b-1)$ by $E\le qb+176$ and $k\ge Q+1+\max(U,1/u)$. For large contacts,
$$
 k(b-2k+2)/(b-k+1)\ge k-90/591>Q+1+1/u=Q^2/u,
$$
and
$$
 u/U-1\ge .97(u-1)>(a+k-3)(u^2-1)/L
$$
using $(a+k-3)(u+1)/L\le31\cdot8/600$. Therefore both sorts of contacts are impossible once the full-domain records are dominant.

## 3. From the core to the actual records

Use the zero scalar reserve height of HIGHER §3. If $h=q+1$, its core already works with $p=2h-1$ rows. If $h=q$, use §1 of this note with $H=E$. For $h=q=8$ use $p=20$ when $b\ge850$, and $p=19$ otherwise. In the latter range $a\ge22$ and $Q>7$: for $U\le1$ this follows from $q=8$; otherwise $c<2L$ gives $Q>ab/(3L)-1/L>7$ using $a\ge22,\ b\ge600$. Consequently $E/B>7+210/(b-10)>7+1/4$, as needed in the last row of the table.

Write $T=\lfloor B/h\rfloor$. We require $p<a,\ T\ge k,\ (a-p)T\ge(a-1)k$. The second is immediate. For the others use the smallest $a=\max(9,3q-2)$ and $b=600$ (or $850$ for the $p=20$ row): for fixed $q,h,p$ the margin increases with either $a$ or $b$. For $h=q+1$, $q=3,\ldots,8$, the respective lower bounds for $(a-p)T$ are $296,118,196,252,292,325$ against $40,54,84,120,162,210$. For $h=q=4,\ldots,8$ they are $148,118,196,168,219$ against $54,84,120,162,210$, except the $p=20$ row gives $210$ against $210$.

For clarity, the passage from any of these core dominance statements to the required record is as follows. The first $h$ general planes span the quotient. Take the first $k$ columns as scalar columns with the $k$ diagonal marks. Besides the marks use the $k$ coordinate products on each spare row $j>p$, then for each unmarked scalar cell $(i,\ell)$ on a base row take $(e_j+e_i)\otimes e_\ell$ assigning any spare row with capacity left. These form a basis of the scalar part with at most $T$ non-mark products per spare row, by the preceding inequalities.

For each such non-mark product $(e_j+x_0)\otimes y$, take $h$ private slots $v_1,\ldots,v_h$ in the core columns on spare row $j$. With $F_i$ the base core maps, a common general $\lambda$ makes the map
$$
 (v_1,\ldots,v_h)\longmapsto\sum_{i=1}^h(F_{x_0}+\lambda F_i)v_i
$$
onto by its leading term. These sums jointly give general scalar prescriptions on the basis modulo the marks, even after imposing independent slots within each spare row: independence is a nonempty open by $hT\le B$. Define the spare map on each slot by $v_i\mapsto\lambda F_i v_i$, zero on a basis completion. This adds one genuine core kernel product per spare-row basis vector, including $(e_j-\lambda e_i)\otimes v_i$. Every scalar product lifts to $(e_j+x_0)\otimes(y-\sum_i v_i)$ in the kernel and each mark stays fixed. By projection onto the scalar columns and then the spare rows, these and the old core products are independent and number $ab-E$. Arbitrary bases on the private core parts are allowed by WIDTHFREE_SECOND §2 and no crossed cell changes. Hence the full record is dominant.

HIGHER §§1–2 now exclude a generic defect of the genuine critical tangent sum, including full support. A nonzero maximal literal tangent minor has integer coefficients and total degree at most $2abc$, so coordinate interpolation on $\{0,\ldots,2abc\}$ yields a bounded integer witness. **O.** This note on its own makes no claim below $b=600$ or below $c=2L-5$.
