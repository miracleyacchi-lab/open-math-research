# Asymmetric nodal factors for bounded first axis

**M (necessary condition).** Fix $a\ge4$. Along any sequence of strict generic defects with $b\to\infty$, $c/b\to\gamma>1$ and
$$
        v=\lim E/b=\frac a{1+\gamma}>1,\qquad
        s=\lfloor r/b\rfloor>\gamma\quad\hbox{eventually},
$$
we have $b-z=O_{a,\gamma}(1)$ and $m+j=O_{a,\gamma}(1)$. Here $z$ is the common generic rank of the marked first-axis slices and $r=R$. In particular the criterion holds for $v\ge2$ (if $\gamma>1$), and for $1+1/(a-1)<v<2$. This statement does **not** require a growing first axis and does not assume large Gale support.

Use §§1–2 of LINEAR_NODAL.md, with a different number of nodes. We give the dimension count in full because the two factors are no longer independently interpolated at all nodes. Pass to subsequences with constant $s$. Put
$$
       t=a-1-s,\quad F=r/b-s,\quad N=a+s-1,\qquad
       \beta=(c-b)/b.
$$
Since $s>\gamma>1$ and $v>1$, $s\ge2$, $t\ge1$, $0\le F<1$ eventually. Choose **one** group of $s+1$ nodes, so that the polynomials of degree $\le N$ taking the same value at all nodes have dimension $a$. As in LINEAR_NODAL.md, take the actual marked conormal incidence with the upper rank constraints, specialize the first coordinates to this curve and the other marks generically, and write a nonzero matrix polynomial realizing it as $M=UV$ by saturated factors. Put $k=\operatorname{rank}_{\mathbb C(T)}M>0$, $u=b-k$, $\lambda=u/b$, $K=k/b=1-\lambda$. Below $T$ is the polynomial variable. The normal-rank loss gives $k-z\le Nk/r=O_a(1)$. The degrees $d_i$ of the independent leading columns of $U$ and the degree bounds $N-d_i$ for the corresponding rows of $V$ satisfy
$$
 d_i\ge s,\qquad N-d_i\ge\lfloor r/c\rfloor\ge1.
$$
Every $U$ evaluation at the nodes has full column rank. Let $k-l$ be the rank of the common node product and write $\ell=l/k$,
$$
 \Lambda=\sum_i(d_i-a+1)_+,\quad
 X=\Lambda/k,\quad
 \tau=\#\{i:d_i\ge a-1\}/k,\quad
 D=\frac1k\sum_i\min(d_i-s,t).
$$
In particular $X\le(s-1)\tau$ and $D\ge t\tau\ge\tau$. Since at most $(1-F)b$ independent columns may have degree $s$ and $t\ge1$,
$$
                     D\ge\max(0,1-(1-F)/K).                 \tag{1}
$$

## 1. An asymmetric count at the nodes

All $V$ evaluations there have the same row space $R_0$, of dimension $k-l$. Choosing that space costs $(k-l)(c-k+l)$ parameters. In row $i$ of $V$, the requirement that its values lie in $R_0$ costs $\min(s+1,N-d_i+1)(c-k+l)$ conditions by polynomial interpolation modulo $R_0$. In particular every row with $d_i\ge a-1$ has **all coefficients** in $R_0$, and the rows have full rational rank, so $\tau+\ell\le1$. Given these $V$ evaluations of rank $k-l$, all $U$ evaluations are independently free before equality is imposed. Their products range over the entire $b(k-l)$-dimensional space of matrices with rows in $R_0$, by surjectivity on each row. Their equality costs $sb(k-l)$ more. Thus the total node cost is at least
$$
 (sk+l-\Lambda)(c-k+l)+sb(k-l)
 =sk(b+c-k)+l(c-k-su)+l^2-\Lambda(c-k+l).                  \tag{2}
$$
The basis gauge has dimension $k^2+\sum_{i<j}(|d_j-d_i|-1)_+$. Its excess over $k^2$ is at least $\Lambda l$: each column of degree $\ge a$ paired with each of the at least $l$ columns of degree $\le a-2$ contributes at least $d_i-a+1$ for the high degree $d_i$.

Use the same free parameter count $k(ac+sc+b)-(c-b)\sum_i d_i$, node cost (2), sample cost $2k(r-N)$ by the actual kernel constraints, and gauge subtraction as in LINEAR_NODAL.md. Existence over generic marks requires strict positivity after subtraction. With $\sum_i d_i=k(s+D)+\Lambda$, the terms containing $\Lambda$ cancel except $u\Lambda$. Divide by $kb$ and use $ac-2r-(c-b)r/b=(a-2)r/b-\sigma/b$. Defining $y=(s-1)\lambda$, the necessary inequality becomes
$$
 \begin{split}
  0\le\Psi&= y(1-\ell-\tau)+\beta(\ell+D-F)+K\ell^2 \\
     &\le y(1-\ell)-\lambda X+\beta(\ell+D-F)+K\ell^2
       <\frac{(a-2)r/b+2N}{b}=O_a(1/b).                     \tag{3}
 \end{split}
$$
We justify nonnegativity next. All counts apply on finitely many integer degree and rank strata in each format; use a dominant stratum. No genericity of $R_0$ or independence of a long list of $V$ evaluations is required.

## 2. The limiting alternatives

Here $s-1>\beta$ with a positive uniform margin for large $b$. If $y\le\beta$, decompose
$$
 \Psi=y(1-D)+\beta(D-F)+y(D-\tau)+(\beta-y)\ell+K\ell^2 .
$$
The first two terms together are nondecreasing in $D$ and bounded below using (1) by
$$
 \begin{cases}
 (s-1-\beta)(1-F)\lambda/K,&\lambda\le F,\\
 (s-1-\beta)\lambda,&\lambda\ge F.
 \end{cases}
$$
If $y>\beta$, use instead
$$
     \Psi=(y-\beta)(1-\ell-\tau)
                +\beta\big(1-F+D-\tau\big)+K\ell^2 .          \tag{4}
$$
All terms displayed in these bounds are nonnegative. When $F$ stays away from one, (3) forces $\lambda=O_{a,\gamma}(1/b)$.

Consider a subsequence with $F\to1$. Then $v=t\ge2$ and $D\ge2\tau$. If $K$ stays bounded away from zero, (1) gives $D\ge1-o(1)$, and the term $y(D-\tau)$ in the first case forces $\lambda=O_{a,\gamma}(1/b)$; (4) excludes the second case. The only remaining alternative on a further subsequence is $K\to0$, in which case $y-\beta$ stays positive with a fixed margin. By (3)–(4),
$$
        1-F=O(1/b),\qquad D=O(1/b),\qquad 1-\ell=O(1/b).
$$
Since $k=o(b)$, integrality gives $l=k$ and all $d_i=s$ eventually.

## 3. The collapsed node product is impossible

In this last alternative $V$ vanishes at all $s+1$ nodes because $U$ is full there. Divide $V$ by the node polynomial to get $V_*$ of row degree at most $t-1$. Its rows still annihilate the third marks at all samples by the saturated factor lemma. The available vector-polynomial spaces for the columns and rows have dimensions
$$
       D_b=(s+1)b-r=O_{a,\gamma}(1),\qquad
       D_c=tc-r=O_{a,\gamma}(1)
$$
respectively, both at least $k$. For the second bound use $r/b+r/c=a+O_a(1/b)$ and $1-F=O(1/b)$. In particular $k$ is bounded.

For each sample $t_i$ and an extra point $\xi$ distinct from all nodes and samples, the full spaces of possible degree-$s$ columns at $t_i$ and $\xi$ evaluate injectively with disjoint images, and likewise the full spaces of possible degree-$(t-1)$ rows. Here is the interpolation argument. In dimension $n$ and polynomial degree $e\ge1$, impose $(e+1)n-D$ independent generic sample conditions $y_h^{\mathsf t}p(t_h)=0$ where $D=O(1)$. For each of $D$ separate coordinate pairs impose $e$ tests on each coordinate at separate sample points, then one test with the sum of the two coordinate functionals at another point. Choose these tests away from the distinguished sample $t_i$, possible since $n\to\infty$. On each remaining coordinate impose $e+1$ tests, using $t_i$ among them. The two entries on a pair are then multiples of polynomials with disjoint sets of $e$ roots, and the sum test fixes their nonzero ratio. At $t_i$ and a general $\xi$ the two evaluation vectors on that pair are independent because the polynomial ratio is nonconstant. The pairs have disjoint coordinate supports. This gives the stated open property for each sample and hence simultaneously, using a common general $\xi$. This argument applies separately to $e=s$ and $e=t-1\ge1$.

In particular $U(t_i),U(\xi)$ have disjoint column spans and full rank, and $V_*(t_i),V_*(\xi)$ have disjoint row spans and full rank. Once the factors are fixed, the conditions $y_i^{\mathsf t}U(t_i)=0$, $V_*(t_i)z_i=0$ cost $2k$ per sample. The equation $y_i^{\mathsf t}M(\xi)z_i=0$ then costs **at least one more** per sample, since the induced pairing is nonzero: the two maps from the constrained spaces to the $k$ coordinates at $\xi$ are surjective. This is a genuine first-arm equation. The vector space of free factors before even quotienting the basis gauge has dimension $k[(s+1)b+tc]=2kr+k(D_b+D_c)$, strictly smaller than $(2k+1)r$ for large $b$. This contradicts dominance. The restriction to the indicated evaluation-rank opens is valid because these are necessary at the generic data in this stratum; the dimension estimate then fixes the factors before charging the sample equations.

Thus $k=b-O_{a,\gamma}(1)$ and the marked-rank bound follows by $k-z\le Nk/r$. Since $m+j=L-w\le L-z$, this concludes the proof.

For the numerical scope, if $v\ge2$ then $\gamma=a/v-1\le a/2-1$, whereas $\lim r/b=a-v>a/2$ because $\gamma>1$. Hence $\lfloor r/b\rfloor>\gamma$ eventually. If $1<v<2$, $s=a-2$ eventually and $s>\gamma$ is equivalent to $v>1+1/(a-1)$. No conclusion is asserted for the smaller interval, or as $\gamma\to1$.
