# A negative receiver and simultaneous rectangular cross tests

Paper proof, unformalized. This is a local compatibility result on all dimensions, not a universal graph allocation. Keep the labels of all the actual rank-one factors, including those supplying only radial arms to a local block. Work over $\mathbb C$ with $4\le a\le b<c<(a-1)(b-1)$, $r=\lceil abc/(a+b+c-2)\rceil$, $L=a+b-2$, $E=ab-r$, $f(u)=u(L-u+1)$ and $\kappa_u=E-f(u)$. Take $r$ generic actual pairs $(x_i,y_i)\in A\times B$. Set
\[
 V=(A\otimes B)/\langle x_i\otimes y_i:\text{all }i\rangle,\quad
 W=V^*,\quad
 H_i=\mathrm{image}_V(A\otimes y_i+x_i\otimes B),\quad
 K_J=(\sum_{i\in J}H_i)^\perp\subseteq W.
\]
Thus $\dim V=E$. For $|J|=u\le a$ one has
$\dim K_J=[(a-u)(b-u)-(r-u)]_+=[\kappa_u]_+$
by quotienting out both marked spans, then imposing the remaining generic decomposable scalar conditions, independent up to capacity by the coordinate product witness. In particular $\dim H_i=L$ since $E\ge L$. All finitely many generic conditions are imposed simultaneously.

## Statement and actual transfer

Let $S,T$ be disjoint sets of respectively $s\ge1,t\ge1$ labels, with $\kappa_s>0$, $\kappa_t\le0$, and $s+t\le a$. Write $\delta=-\kappa_t$. Place each group on its own coordinate slice of the third axis. The donor relation space on $T$ is
\[
 D_T=\ker\left(\bigoplus_{i\in T}H_i\longrightarrow V,\ (h_i)\mapsto\sum_i h_i\right).
\]
It has dimension $tL-E=t(t-1)+\delta$. Choose pairwise distinct scalars $d_i$ on $T$. The whole one-way transfer to the surviving $S$-slice is the actual map
\[
 \Psi_{T,S}:D_T\longrightarrow V/\sum_{i\in S}H_i,\qquad
 (h_i)\longmapsto \left[\sum_{i\in T}d_i h_i\right].
\]
Indeed all third-axis arms already give the radial subspace on every slice. In the quotient by these arms let each third factor in $T$ move from $e_T$ to $e_T+\epsilon d_i e_S$; the relation cancels the $T$ part and division by $\epsilon\ne0$ gives exactly the displayed vector on $S$. There is no free choice of separate weights for ordered crosses. The source kernel includes both the $t(t-1)$ ordinary cross relations and its extra $\delta$ dimensions.

**Single-donor theorem.** The generic rank is exactly $\min(\kappa_s,tL-E)$. In particular the extra $\delta$ dimensions can be used simultaneously with all ordinary crosses, up to the target capacity.

**With further cross inputs.** Let disjoint additional groups $R_j$ of sizes $u_j$ send all their ordinary ordered crosses to $S$. A group of size $u$ supplies the images of $x_i\otimes y_h$ for distinct $i,h$ in the group: the two appearances in $H_i,H_h$ cancel before perturbation and give a nonzero scalar multiple of this cross after perturbation with distinct weights. Define
\[
 N=r-s-t-\sum_j u_j,\quad C=t(t-1)+\sum_j u_j(u_j-1),\qquad A'=a-s,\quad B'=b-s.
\]
In the quotient by both $S$ spans, suppose the product rectangles from $T,R_j$ together have dimension $t^2+\sum_j u_j^2$. Sufficient tests for that hypothesis appear below. Then the simultaneous transfer cokernel has dimension at most
\[
 [\kappa_s-C-\min(\delta,N)]_+.
\]
If $N\ge\delta$ this is equality, and the rank is $\min(\kappa_s,C+\delta)$. Without the inequality on $N$ this is a sufficient bound and not an equality claim. Other groups need not be negative since only their obvious crosses are used.

## Incidence proof

Dualize the map at $S$. A nonzero surviving covector $F\in K_S$ kills $\Psi_{T,S}$ if and only if there is $G\in W$ with
\[
 G-d_iF\in K_{\{i\}} \quad(i\in T).
\]
Indeed the weighted functional on $\bigoplus H_i$ vanishes on the kernel of summation precisely when it factors through summation. The lift $G$ is unique since the sum over $T$ is $V$. For two different indices in $T$, evaluating at the cross yields $d_iF(x_i,y_h)=G(x_i,y_h)=d_hF(x_i,y_h)$, hence $F$ vanishes on the entire $T$ rectangle including its diagonals. It also kills each $R_j$ rectangle by the additional crosses and radial conditions.

Two degeneracies cannot occur over generic pairs:

1. $F$ has rank at least two. Indeed $r\ge ab(b+1)/(a+2b-1)>a(b+1)/3\ge a+b-2$ since $(a-3)(b-2)\ge0$. A nonzero decomposable bilinear form can vanish at at most $(a-1)+(b-1)$ generic pairs, using the linear general position on each axis.
2. $G$ is not proportional to $F$, including proportionality by zero. Otherwise $F$ belongs to all $K_{\{i\}}$ for $i\in S$ and for all but at most one $i\in T$ by distinctness of the $d_i$. These contain a set of $t$ labels because $s\ge1$, contradicting $\dim K_J=0$ for $|J|=t$.

Now fix generic pairs in $S,T,R_j$, deferring only the $N$ remaining labels. Before those last radial tests, the available dimension for $F$ is
\[
 A'B'-t^2-\sum_j u_j^2=N+\kappa_s-C .
\]
Given $F$, the equations at $T$ prescribe the entire $T$ rows and columns of $G$. They are compatible on their overlap because the $T$ rectangle of $F$ is zero. Their homogeneous freedom is $(a-t)(b-t)$. Imposing the $s+\sum_j u_j$ radial tests on $S,R_j$ leaves either no solution or affine dimension
\[
 [(a-t)(b-t)-s-\sum_j u_j]_+=[N-\delta]_+ .
\]
These scalar conditions on the homogeneous freedom have generic rank up to capacity: after fixing $T$, projections of all other indicated pairs are independently generic in the two complementary quotients. This open condition coexists with the rectangle rank condition; it does not require that $F$ be generic.

Projectivize $(F,G)$ by their common scale. Over the nondegenerate locus just proved necessary, the two equations $F(x,y)=G(x,y)=0$ on each remaining pair have codimension at least two. Indeed a bilinear form of rank at least two is irreducible (a proper factorization would have bidegrees $(1,0),(0,1)$), and the second form is not a multiple. Each remaining pair is a separate variable. Thus the projective incidence dimension relative to the $N$-pair base is at most
\[
 N+\kappa_s-C+[N-\delta]_+-1-2N
 =\kappa_s-C-\min(\delta,N)-1.
\]
Generic fibers of dominating components satisfy this upper bound; the other components miss a generic point. By uniqueness of $G$ the projective fiber is the projectivized surviving covector space there. The stated upper bound follows. When $N\ge\delta$, the opposite bound follows from the sum of the source dimensions $C+\delta$. With no $R_j$, $N\ge\delta$ holds because $(a-t)(b-t)\ge s^2\ge s$; the rectangle assumption is automatic since $s+t\le a$. This proves the single-donor theorem.

## Verifiable rectangle conditions

Write $n_i$ for the list of sizes $t,u_1,\ldots$. The following two independent options suffice.

* $\max n_i\le A'$ and $\sum n_i\le B'$. All second-factor projected vectors are independent and each first-factor group is independent.
* $\max n_i\le A'/2$ and $\sum n_i^2\le A'B'$. To see this, fix a rank $k$ bilinear form on the quotient. For a size $n$ rectangle stratify its first-factor vectors by the dimension $p$ of their images under this form. The codimension of this stratum is $(n-p)(k-p)$, and the second-factor tests cost $np$. Their sum is at least $n^2-(n-k/2)_+^2$, by minimizing over $p$. Summing independent groups, the possible lost cost is at most $\sum n_i^2(1-k/A')^2\le (A'-k)(B'-k)$ since $k\le A'\le B'$. This is already paid for by the codimension of the rank-$k$ stratum. Projectivizing the form and applying the same generic-fiber argument proves that the annihilator has dimension at most $A'B'-\sum n_i^2$, hence the rectangles are independent.

More generally one may use the exact dimension $D$ of the sum of the projected rectangles instead of the hypothesis of independence: replace $C$ everywhere in the upper bound by $D-t-\sum u_j$. The proof is unchanged. No equality claim is made in the dependent-rectangle case.

## Applicability and limits

In the adjacent non-equality case $f(s)<E<f(s+1)$ with $t=s+1\le a$, $s+t\le a$ is automatic. Indeed $E\le abL/(a+2b-1)< f(a/2)$; after clearing denominators the strict difference has positive factor $a^2/2-3a/2+b+1$. The function $f$ is increasing up to $a-1$ for $b\ge a$ (use $f(j+1)-f(j)=L-2j$). Thus $s<a/2$. For $s=1$ the one-way inequality $\kappa_s\le tL-E$ is exactly $2E\le(t+1)L$. For general $s$ the known width-two mixed lemma independently gives full two-slice spanning whenever $2E\le(s+t)L$ and $2\le s+t\le a$, using arbitrary distinct directions for both groups. One-way first-order rank should not be confused with that stronger two-slice conclusion.

For separate directed transfers with one outgoing target per source, the images of the source relations are supported on their respective target coordinates, so local full-rank conditions can be glued by the finite intersection of their nonempty opens on the same pair space. The rank increment on the original tangent map follows either by adjoining these divided relations and specializing at zero or by retaining a nonzero minor at finite nonzero $\epsilon$. This does not allow a single source to spend the same relation in multiple receivers independently. Compatibility of multiple negative donors on a common receiver, arbitrary global allocations, and unrestricted H3 are not claimed by the single-negative result.
