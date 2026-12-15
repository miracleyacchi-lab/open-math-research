# Shared input: genuine nodal specialization and saturated factors

This file records §§1–2 of the linear-nodal proof used by ASYMMETRIC_NODAL.md. The bounded-first-axis argument sets its own number of node groups and does not import the large-a parameter-count conclusion.

## 1. The specialization

Write $A,Y,Z$ for the axes of dimensions $a,b,c$, and $r=\lceil abc/(a+b+c-2)\rceil$. We pass to a subsequence with $c/b\to\gamma\in[1,C]$, so $r/b=(\gamma/(1+\gamma)+o(1))a$ and $r/c=(1/(1+\gamma)+o(1))a$. If generic tangent surjectivity fails, the actual conormal kernel has positive dimension. On the generic rank open this is an irreducible vector bundle. The ranks of $T(x_i,-,-)$ at its general point coincide by permutation symmetry; call the rank $z$, distinct from the third-factor label $z_i$. These ranks are positive since the first marks span and $T\ne0$.

Fix a positive integer $s$ and put
$$
       J=\left\lfloor \frac{r}{(s+1)c}\right\rfloor,\qquad
       g=sJ,\qquad N=a+g-1 .
$$
Choose $J$ disjoint groups of $s+1$ distinct complex nodes and let $\mathcal L$ be the space of polynomials $P$ of degree at most $N$ taking a common value within each group (possibly different values for different groups). Since $(s+1)J\le N+1$, interpolation gives dimension $a$. Constants belong to it. A basis identifies the evaluation vector with a nonzero $x(t)\in A$. For $r$ distinct parameters $t_i$ disjoint from the nodes, specialize the first factors to $x(t_i)$; take $y_i,z_i$ general.

Over **every** specialization there exists a nonzero conormal with all these slice ranks at most $z$. Indeed the genuine incidence equations together with the upper rank conditions are closed after projectivizing the tensor, and their projection to the space of marked triples is proper and dominant. Thus we obtain a nonzero polynomial matrix
$$
                   M(t)=T(x(t),-,-),\quad \deg M\le N
$$
taking equal matrix values within each node group, and
$$
 M(t_i)z_i=0,\quad y_i^{\mathsf t}M(t_i)=0,\quad
 y_i^{\mathsf t}M'(t_i)z_i=0,\quad
 \operatorname{rank}M(t_i)\le z .                           \tag{2}
$$
The derivative condition follows from the actual first arm $T(-,y_i,z_i)=0$. The polynomial is nonzero because the chosen polynomials form a basis of $\mathcal L$.

Write $k$ for its normal rank and $u=b-k$. A nonzero $k$-minor has degree at most $Nk$, so
$$
       \sum_{i=1}^r(k-\operatorname{rank}M(t_i))\le Nk,\qquad
                       k-z\le Nk/r=O_C(1).                 \tag{3}
$$
The loss at a point bounds its vanishing order from below by constant row operations. In particular $k>z$ is allowed; no unsupported specialization of a lower rank bound is used.

## 2. Saturated polynomial factors

In the rational column span of $M$, take the module of polynomial vectors $p$ satisfying $y_i^{\mathsf t}p(t_i)=0$ for all $i$. It is a free $\mathbb C[t]$-module of rank $k$: it is contained in that rational span and contains all columns of $M$. Choose a basis $U_j$ with independent leading coefficient vectors. If a dependence occurs, replace a maximal-degree participant by its combination with the others, multiplied by appropriate nonnegative powers of $t$ to align the degrees. This unimodular operation decreases the sum of degrees and the process terminates. Write $U$ for the matrix of basis columns and $d_j=\deg U_j$. Then
$$
          M(t)=U(t)V(t),\qquad \deg V_{j,*}\le N-d_j.
$$
Independence of leading vectors prevents cancellations in the highest degree of a combination of the columns. No coefficient row is zero because the product has normal rank $k$.

Crucially, $V(t_i)z_i=0$ **even if the rank drops there**: $M(t)z_i/(t-t_i)$ is a polynomial column in the module. At $t_i$ use the third equation in (2); the other sample conditions hold directly. Unique coordinates in the basis imply the divisibility of $V(t)z_i$ by $t-t_i$. Also $U(\xi)$ has full column rank at every point $\xi$ outside the samples. Otherwise $U(t)v/(t-\xi)$ for a nonzero constant kernel vector $v$ would belong to the same module, contradicting uniqueness of polynomial coordinates. In particular $U$ is full rank at every node.

The $r$ generic conditions on vector polynomials $p$ of degree at most $d$, namely $y_i^{\mathsf t}p(t_i)=0$, have rank $\min(r,(d+1)b)$. Grouping the $y_i$ as coordinate vectors and using Vandermonde interpolation proves the claim on a nonempty open. The analogous statement for the third marks holds with $c$. Thus
$$
          d_j\ge\lfloor r/b\rfloor,\qquad N-d_j\ge\lfloor r/c\rfloor .
$$
For $e=\sum d_j$ and $r=q b+t$, $0\le t<b$, at most $b-t$ basis columns may have degree $q$ since the dimension at that degree is $b-t$ and these columns are independent. Consequently
$$
             e\ge kq+\max(0,t-u)\ \ge\ k r/b-u.             \tag{4}
$$
