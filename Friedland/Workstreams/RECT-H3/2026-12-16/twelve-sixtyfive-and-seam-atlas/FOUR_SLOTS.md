# Four-slot lifting above height four, and the twelve-row upper flank

**M+C.** In strict rectangular H3 assume $a=12,\ b\ge62,\ c\ge2L-5$, $L=b+10,\ R=\lceil 12bc/(L+c)\rceil,\ E=12b-R$. The critical tangent sum has full rank $12bc$ and a bounded integer-grid witness exists. The finite auxiliary calculation in this proof consists only of six extra differential matrices, with at most 112 columns, for a core statement at arbitrary width.

Use the following frozen RECT-H3/2026-12-16 inputs at 43bae3607abe7242e4c23cc53e7fd4f7fe8072a9: eleven-hundred-and-fourth-gap/ELEVEN.md §1 and core8.py; full-second-width-and-small-axis-closure/WIDTHFREE_SECOND.md §§1–3 (SECOND), five-rows-and-third-width/HIGHER.md §§1–3, first-gap-and-widthfree-third/THIRD.md, and their listed inputs. In particular we seek the **joint** record on one domain containing the mandatory crossed cells, with the precise group of changes of SECOND §1.

## 1. A core and a scalar basis

Use six selected marks, eight base rows, and four spare rows $j=9,\ldots,12$. Write $B=b-6\ge56$ for the number of private core columns, $Y_0$ their space, and $Y_s$ for the six scalar columns. Reserve scalar dimension $13$ and write $H=E-13$ for the core dimension. In this section and §2 assume only
$$
                  3B<H\le4B+B/3 .                          \tag{1}
$$

By ELEVEN §1 one can realize six general $B$-plane row images $U_i=F_i(Y_0)$ in $V'$ of dimension $H$ by a genuine quotient on the eight base rows when $3B<H\le4B$. For $4B\le H\le4B+B/3$ extend that result using the two adjacent block types $(1,4),(2,9)$. Indeed use $H-4B$ copies of the latter and $B-2(H-4B)$ of the former. The companion extra8.py is exactly the ELEVEN §1 differential test with this two-type list. For each distinct-block ordered type pair and each same-block diagonal the systems have full column ranks $32,32,64,56,112,112$ in log order over GF(1009). The coordinate tests for independence and row injectivity are included. The same minor-lifting, block decomposition and intersection of nonempty opens in ELEVEN §1 apply. Thus the eight-row core has its entire kernel spanned by actual independent products and realizes general row planes throughout (1).

Take the scalar map $\psi:\mathbf C^{12}\otimes Y_s\to\mathbf C^{13}$ general killing the six diagonal marks. By SECOND §3.1, its kernel has a product basis comprising the marks and $11\cdot6-13=53$ products of the form
$$
       z=(e_j+x_0)\otimes y,\qquad x_0\text{ supported on the base rows},
$$
with at most 14 per spare row: the two allocation requirements are $14\ge6$, $4\cdot14\ge53$. Here $13=8+6-1$ and $8\cdot6-6\ge13$.

We need a genericity assertion about these products. Within the list for each fixed $j$ all coordinates of each $y$ are nonzero and any two different products have independent $y$-vectors when restricted to **any** two scalar coordinates. To see this, in the chart with coefficient of $e_j$ normalized to 1 and $y$ projective, the candidate product space has dimension $8+5=13$. Each point imposes 13 independent linear equations on $\psi$, since the product is nonzero modulo the diagonal marks. Thus for general $\psi$ this chart has at most a zero-dimensional solution set, and even one zero coordinate of $y$ is excluded by the same incidence bound. Two distinct solutions with the same projective $y$ would give the full affine line of solutions by varying $x_0$ between them. If the projective $y$-vectors differ, the two products are independent modulo the marks by their row $j$, so they impose 26 independent equations. Dependence after restriction to any specified pair of coordinates is a proper closed condition on the ordered pair space of dimension 26, hence is generically excluded. All statements apply simultaneously at the four rows. This argument does not require the basis to be selected independently of $\psi$.

## 2. Private vertical directions remove a fifth slot

On the scalar columns write the desired record as $(C,\psi)$ in $V'\oplus\mathbf C^{13}$, killing the marks; on each of the first six core rows use $(F_i,0)$. This normalization suffices by SECOND §2, since each selected tangent domain has $12+6-2\ge13$ scalar directions. For $H\le4B$ the first four general planes span, so HIGHER §3 already supplies the lifts with 14 groups of four slots per spare. Now suppose $H=4B+d$ with $0<3d\le B$.

Color the products assigned to each spare row by edges of the complete bipartite graph on $\{1,2,3\}$ and $\{4,5,6\}$, with at most two products per edge on that row. This is possible since $14\le18$. For an edge $\{r,s\}$ put
$$
 I_{rs}=\{1,\ldots,6\}\setminus\{r,s\},\qquad
 D_{rs}=V'\Big/\sum_{\ell\in I_{rs}}U_\ell,\qquad \dim D_{rs}=d.
$$
For each $r$ the map from $U_r$ to the direct sum of the three $D_{rs}$ at its incident edges is onto. First the map from $V'$ is onto: $U_s$ surjects onto its own $D_{rs}$ because five general planes span, and vanishes at the other two target quotients. This map is determined by the other five planes, so restriction to the general $U_r$ remains onto by $B\ge3d$. Intersect these six open conditions.

For each private scalar cell $e_j\otimes e_i$ with $j>8$, $i\le6$, we may add a vector $e_i\otimes w_{ji}$ with $w_{ji}\in Y_0$ by an allowed change in the joint domain. This triangular automorphism fixes all crossed cells, preserves every individual domain, and changes the cell's core value by $F_iw_{ji}$ with no change to $\psi$. Thus for each product $z$ on spare row $j$ at edge $\{r,s\}$ the required equation, using only four slots $v_{z\ell}$ in that spare's core, is
$$
 C(z)=\sum_{\ell\in I_{rs}}(\lambda F_\ell+F_{x_0})v_{z\ell}
            -\sum_{i=1}^6 y_i F_i w_{ji},\qquad
 F_{x_0}=\sum_{i\le8}(x_0)_iF_i .                            \tag{2}
$$
All $w_{ji}$ are shared across the products on that spare row.

These simultaneous linear prescriptions are onto for a general common $\lambda$. Scale the four slot columns per product by $\lambda^{-1}$ and first set $\lambda^{-1}=0$. Modulo the four chosen planes the remaining demand is in $D_{rs}$, with coefficients $-y_r,-y_s$ on the two projected vertical variables. There are at most two demands per edge on a given spare, solved simultaneously by §1's two-coordinate independence. At each endpoint the three projected choices lift to a **single** $F_i w_{ji}$ by the just-proved surjectivity. The remaining four-plane parts are filled separately by the slot variables of each product. Thus a full minor is nonzero at that scaled limit, hence also at a general finite nonzero $\lambda$.

For each spare all the $v_{z\ell}$ there may simultaneously be required independent: at most $4\cdot14\le B$ are used. This is a nonempty open of the variable space and the image of this open is dense under the surjective prescription map. The $C(z)$ are independently free because these $z$ together with the marks are a basis of the scalar kernel. Thus the required solutions exist for general $C$ killing the marks, without requiring independence after arbitrarily fixing a special right side.

Prescribe the spare core map $G_j v_{z\ell}=\lambda F_\ell v_{z\ell}$ on the independent slots and set it to zero on a basis completion. We obtain actual kernel products $(e_j-\lambda e_\ell)\otimes v_{z\ell}$ and the spare basis-completion products. By (2), after the allowed vertical changes the scalar product lifts to
$$
                  (e_j+x_0)\otimes\Big(y-\sum_{\ell\in I_{rs}} v_{z\ell}\Big).
$$
The marked diagonals remain kernel products. Independence follows first by projecting to the scalar columns, then onto the spare core rows, then using the original core basis. Their total is $(8B-H)+4B+(72-13)=12b-E$. The map is onto by its core and scalar parts. Reversing the allowed domain changes proves the required **joint** record dominance. In particular no artificial independent tangent planes or extra rows are being inserted.

## 3. The scalar contradiction

Take $E>3b$ by THIRD. Since $c\ge2L-5$,
$$
 E\le\frac{12bL}{3L-5}=4b+\frac{20b}{3b+25}<4b+7 .
$$
Thus $3B<E-13\le4B+17\le4B+B/3$, as required above. Put $Q=E/L,\ u=Q-1,\ U=L/(c-L)$. Since $L\ge72$,
$$
 3-30/L<Q\le4-\frac{100}{3L-5},\qquad
 3/2<u<3,\qquad U\le L/(L-5)\le72/67 .
$$
Now $\lceil E/(b-1)\rceil\le5\le7$ and $Q+1+\max(U,1/u)<6$ since $5/(L-5)<100/(3L-5)$. This contradicts HIGHER (2) in the small-contact case at $k=6$. For the large-contact case
$$
 \frac{67}{72}u-1-\frac{15}{72}(u^2-1)>0
$$
by concavity and the two endpoints $3/2,3$. Hence HIGHER (3) holds, whereas
$$
 6\eta=6(b-10)/(b-5)\ge312/57>16/3>Q^2/(Q-1).
$$
This excludes the required large-contact inequality. Thus the generic tangent sum has full dimension at either support. A nonzero full minor of degree at most $2abc$ gives a witness in the required integer grid by interpolation.
