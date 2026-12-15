# Closing the seam $b=2(E-b)$ by a movable companion and open first arms

**M+C.** With $n=a-2$, $f=E-L>0$, $d=E-b=f+n$, let $5\le a\le10$ and put $k=\max(a,6)$. For every strict long-third format with
$$
                    2d\le b<2d+k                              \tag{A}
$$
the full actual critical tangent rank and bounded integer-grid witness follow. The three remaining scalar cases require the accompanying exact genuine-rank certificates. Together with CHARGED_SCHUBERT and SHARED_SPINE this gives every $a\ge5$ with $2E\le3b$, without a further width or slack condition. It is not a conclusion for every $E>3b/2$.

Use the notation and actual radials of TWO_FREE_OFFSETS §1 and the movement estimates (1)–(3) of CHARGED_SCHUBERT. We may suppose $f\ge10$ by the archived closures.

## 1. More economical scalar equations

Use $(2,2,2)$ for $a=5$; otherwise two size-two batches and the remaining $n-2$ batches of size one. There are $k$ total marked labels. Put $b_0=b-k$. The numerical facts used below are
$$
 b_0\ge 2f,\quad b_0\ge d,\qquad
 R_g=\big((t_g+1)f-b_0\big)_+\le f\quad(t_g=2),\quad
 R_g=0\quad(t_g=1),\qquad
 \sum_{g\ne h}R_g\le2f .                                     \tag{1}
$$
Indeed $2n\ge k$, $f\ge n$ and at most two opposing batches have size two. The earlier requirement $b_0\ge2d$ is **not** being used.

### Generic core with a movable anchor

Fix the surjection $P:Y_0\to D$. As in TWO_FREE_OFFSETS take principal rows $F_{p_g}=(A_g,P)$ on the core, and the inclusion $F_0$. Choose independent general $A_g$ and general subplanes $\bar K_i$ of dimension $f$ in their corresponding $d$-plane pencil annihilators $\bar H_i$. Their restrictions to $Y_0$ are injective. These tuples dominate general $\bar K_i$ by the affine-bundle proof of TWO_FREE_OFFSETS: it only needs $t_g f\le b_0$ and the balanced-shift witnesses. In particular when $b_0<2d$ some balanced lengths are one; the Vandermonde dimension formula $\sum_v \min(u,h_v)=\min(ud,b_0)$ remains valid. For any one such $i$, the generic restricted $\widehat K_i$ has intersection of dimension $(f+d-b_0)_+$ with $\operatorname{row}P$, by the same dominance. No disjointness with the entire restricted $\widehat H_i$ is required.

For the companion row use a variable linear combination of principal rows
$$
 e_*=\sum_g c_g e_{p_g},\qquad \sum_g c_g=1,\qquad
 A_*=\sum_g c_g A_g .
$$
Over the open where $(A_*,P)$ is a balanced shift up to changes of basis, choose such a change and the corresponding companion $F_2=(B,P)$ with last shift coefficient 1 in every block. Length-one blocks cause no problem: each has its one private radial and needs no adjacent products. On a chart $c_h\ne0$ the first space is spanned by $e_0,e_*,e_2$ and the remaining $e_{p_g}$ with $g\ne h$. When $A_g-A_*$ has simple spectrum for these $g$, the eigenvector radials relative to $e_*$ give the entire core kernel in addition to the three-row companion kernel. This is a nonempty open, as is seen at $c_h=1$, all other coefficients zero.

These choices lie in one irreducible parameter family. More explicitly, fix a balanced shift with $D$-map $P$. Its changes preserving this map are the group of block upper-triangular output changes $(T,H;0,J)$ with $PT=JP$, and matching domain change by $T$ (or its inverse in the precomposition). This group is irreducible: $T$ preserves $\ker P$, $J$ is its induced quotient action and $H$ is arbitrary. On $c_h\ne0$ choose the coefficients, that change, and all $A_g$ except $A_h$ freely. The shifted $A_*$ determines $A_h$ uniquely. Generic-rank conditions are open, and the choices of $\bar K_i$ are Grassmannian bundles. The charts overlap on a dense open with all coefficients nonzero: for general $A_g$ each individual and averaged pencil is in the nonempty balanced orbit and the required simple spectra are open. Consequently nonempty open conditions established by specializing to $e_*=e_{p_h}$ for **a single label** can be intersected across labels. We never use several different companion rows in the final quotient.

### The rank computation at a scalar label

Retain (2)–(3) of TWO_FREE_OFFSETS at a label $j$ of batch $h$. Thus $F_0y_j=s_j+z$, $z=(z_Y,z_D)$, the own principal has value $\lambda_j(s_j+z)$, and for each other nonzero row $l$ its value is $\mu_l(s_j+z)+(u_l,v)$ with the same $v\in D$. All scalar lifts of the $\bar K_i$ to $s_j$ are prescribed. We impose the own-batch equations determining $z_Y=z_*+Tz_D$ as there, with $z_D$ still free.

Instead of prescribing a basis $g_l$ of the annihilator of $\bar K_j$ in $\bar H_j^*$ in advance, impose only
$$
        \phi(u_l,v)=0\quad(\phi\in\bar K_j).                  \tag{2}
$$
The full basis condition is restored as an open condition below. For the companion take $(u_2,v)=(F_2-\mu_2F_0)w$ on the core. The available $v$ form a subspace $V_j\subset D$ with
$$
                         \dim V_j\ge\min(d,b_0-f)\ge f.
$$
Indeed the rank of the $f$ tests (2) on $w$ is $f$ by the leading coefficient in $\mu_2$, and their stack with $P$ has rank at least $\min(b_0,d+f)$ by the preceding generic intersection of $\widehat K_j$ with $\operatorname{row}P$. Compute the projection of the kernel by subtraction.

Each opposite batch $g$ has exactly the compatibility comparisons (6) of TWO_FREE_OFFSETS, now with $C_j=\widehat K_j$ of dimension $f$, zero prescribed functional and the lift of $\bar K_j$ in place of the lift of $\bar H_j$. There are $R_g$ such comparisons by (1). For the one-label rank test specialize $e_*=e_{p_h}$. Then $B$ and $V_j$ involve only the own batch and its companion choice. Each opposite batch has arbitrary generic hats and freely generic lifts, independently of these data. The intersection plane and its $\Lambda_g$-weighted plane are direct by $2R_g\le2f=t_g f$ for the size-two batches; the size-one batches require no comparison. As before the lift values on these two planes give independently arbitrary coefficients on $(v,z_D)$. Thus the stack still has full row rank on $V_j\oplus D$, since its dimension is at least $2f$ by (1). The comparison rank and the other rank requirements are open on the common irreducible family just described: one can work in ordinary minor charts for the kernels and lifts, with $V_j$ of its maximal dimension $\min(d,b_0-f)$. This proves simultaneous solvability of all required linear equations for arbitrary scalar graph lifts. The relative-to-companion difference radials still exist since $A_g-B-(\mu_{p_g}-\mu_2)I$ is invertible for general scalar parameters.

### Recovering the full first-arm rank without prescribing it

For fixed core and generic scalar parameters in the simultaneous rank open, include the initially free graph lifts to each $s_j$ as base variables. Over this affine space the solutions of the preceding linear systems form affine bundles: there is no rank change with the scalar graph values, and the systems are solvable for arbitrary values. Choices of scalar columns at different $j$ are separate. Thus an open condition on solutions which is nonempty for **some** lifts dominates a dense set of lifts.

For one label set $z=0$ and all own-batch graph values on $s_j$ to zero. The map $\bar H_j(F_2-\mu_2 F_0)$ has full row rank $d$ by the leading coefficient and injective restriction to $Y_0$. Therefore choose $w$ so the resulting companion evaluation on $\bar H_j$ is any fixed nonzero functional vanishing on $\bar K_j$. Set $v=Pw$. For each opposite principal choose $u_{p_g}$ so these evaluations on $\bar H_j$ complete a basis of the annihilator of $\bar K_j$, possible since the restrictions to $Y_0$ are injective. Now choose each opposing graph lift on $s_j$ to satisfy its own pencil equations (5) of TWO_FREE_OFFSETS: the needed scalar $\lambda_i-\mu_{p_g}$ is nonzero. These are freely separate graph values for those labels. This exhibits the required nonempty open, hence it holds for generic prescribed lifts with suitable scalar choices. The construction can be made simultaneously for all labels. It uses only the single movable companion chosen on the common core; at nonzero parameters all the independent radials and both-arm checks are exactly those in TWO_FREE_OFFSETS. This proves genuine dominance for $k$ full pair tangents throughout (A).

## 2. Exact closure

Here $c>E$ since $c/L>a/(1+\delta+1/b)-1$ with $\delta=d/b\le1/2$ and $b\ge26$. Put $u=f/L$, $\alpha=1-L/c$ as in CHARGED_SCHUBERT. For $f\ge100$ we have $\alpha>.565$, $u>100/260$ since $b<2d+k$, $k\le10$, $n\le8$, and $u\le1/2$. With $k\ge6$ this contradicts (2) of CHARGED_SCHUBERT by substitution at the lower endpoints.

**C.** The exact scalar replay for $10\le f<100$ uses the full critical $c$ intervals, the whole seam (A) and the same inequalities (1)–(3) of CHARGED_SCHUBERT. It leaves exactly $(5,30,82),(5,35,95),(6,32,114)$. These three cases are closed by the accompanying actual pair/Gale certificates, not by the scalar test. The resulting full tangent minor gives the prescribed grid witness as before.
