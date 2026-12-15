# A sharpened nodal gauge and disjoint low-degree node images

**M.** Fix $a\ge5$ and put $s=a-2$, $h=s-1$. Along any sequence of strict long-third formats with $b\to\infty$, suppose
$$
  \frac Eb\longrightarrow 1+\delta,\qquad
  0<\delta\le\frac1{s+1},\qquad
  \Phi_s(\delta)=-1+(s^2+s+2)\delta-(3s+1)\delta^2>0.            \tag{1}
$$
Then the actual critical tangent spaces span the ambient space eventually, and give the H3 integer-grid witness. In particular, for fixed first axis the lower-ratio seam remaining from this argument and ASYMMETRIC_NODAL.md is at most the smaller positive-root threshold of $\Phi_s$, of order $1/a^2$, not $1/a$. The endpoint $1/(s+1)$ is included. The smaller root is **not** included.

We use the specialization and parameter count in ASYMMETRIC_NODAL.md, §1 of that proof but **not** its assumption $s>\gamma$ or the nonnegativity argument following (3). The contradiction uses OLD_CODE_GROWTH.md, specifically its fixed-axis growth consequence. Below $\delta_b=E/b-1,\ \beta=(c-b)/b\to\beta_0=(s-2\delta)/(1+\delta)\ge h$. Indeed $r=R$ and $E=ab-r$ imply $c/b\to a/(1+\delta)-1$. We have $\lfloor r/b\rfloor=s$ eventually and write $F=r/b-s=1-\delta_b$.

## 1. Sharpened lower score

Suppose there is a sequence of generic defects. Use one group of $s+1$ nodes as in ASYMMETRIC_NODAL.md. Keep its $k,u,K=k/b,\lambda=u/b=1-K$, $l,\ell=l/k$, $\tau,\Lambda,X=\Lambda/k$, and write
$$
   z_0=l/b,\qquad q=(1-\tau-\ell)K .
$$
Here $q$ only measures a low-degree part of the common node rank. It is not $E/L$. The number of degree-$s$ columns of the saturated factor $U$ is $(1-\tau)k$, all other columns have degree at least $s+1=a-1$, and $D=\tau$. By (1) of that manuscript and $\tau+\ell\le1$ we have
$$
    0\le q,\qquad q+z_0\le\delta_b,\quad q+z_0\le K,\quad
    0\le X\le h\tau .                                          \tag{2}
$$
For the gauge, pair every column of degree $\ge a$ with **all** degree-$s$ columns, not merely $l$ of them. This gives gauge excess at least $\Lambda(1-\tau)k$, an improvement of $\Lambda q b$ over the bound $\Lambda l$. The upper bound of (3) there therefore gives the following necessary inequality (we give the unrelaxed expression):
$$
   S=h\lambda(1-\ell)-(\lambda-q)X+
               \beta(\delta_b-q/K)+z_0^2/K
           \ <\ \big((a-2)r/b+2(a+s-1)\big)/b=O_a(1/b).        \tag{3}
$$
As in the cited paper the possibly negative term from $\sigma$ has only been discarded, not reversed. No additional sample equations are being claimed.

## 2. Disjoint images of the low-degree space

The complete space of degree-$\le s$ vector polynomials $U_0(T)$ with $y_i^\top U_0(t_i)=0$ at the $r$ generic samples has dimension $d=(s+1)b-r=\delta_b b$. For any fixed $j$ distinct nodes among the $s+1$ nodes, with $2\le j\le s+1$ and $jd\le b$, the $j$ images of this whole polynomial space by evaluation are in direct sum and each evaluation is injective.

Here is a specialization proving the required open property. For each of $d$ groups of $j$ coordinates, fix a vector polynomial of degree $s$ with components coprime, including the constant one and $T^s$, with the $j$ evaluation vectors independent. For instance take exponents $0,\ldots,j-2,s$ with generic distinct nodes. Impose $j(s+1)-1$ independent sample conditions on the group that annihilate just this line of polynomials. To see these are available at distinct sample points away from the nodes, take all functionals evaluating at such points and orthogonal to the chosen vector there. Any vector polynomial in their common kernel is pointwise proportional to the given vector polynomial, hence a polynomial multiple by the constant component, and that multiple is constant by the degree-$s$ component. Thus the functionals span the desired hyperplane in the dual. One can repeatedly exclude any finite list of points without changing their span, so choose all samples distinct. On the leftover coordinates impose $s+1$ independent samples per coordinate. This uses exactly $(s+1)b-d=r$ labels, and proves the open property for general samples and general nodes. The nodal factor proof allows such choices. In particular this property is forced on the degree-$s$ columns even though those columns may depend on all the marks.

At any node the common product has column space of dimension $k-l$. Its intersection with the image of the low columns has dimension at least $(k-l)-\tau k=qb$, since the high columns together occupy at most $\tau k$ dimensions. These intersections lie in direct sum at the $j$ nodes by the preceding argument. Consequently
$$
                        K\ \ge\ jq+z_0.                       \tag{4}
$$
Use $j=s+1$ when $\delta<1/(s+1)$, and $j=2$ at equality. In either case $jd\le b$ eventually.

## 3. Both signs of the gauge coefficient

If $\lambda<q$, drop the nonnegative $X$ term in (3). Since $q\le\delta_b$, completing the square in $z_0$ gives
$$
 SK\ \ge\ h\lambda(K-z_0)-\beta\delta_b\lambda+z_0^2
       \ \ge\ \lambda\left[h(1-\delta_b)-\beta\delta_b-h^2\delta_b/4\right].
$$
The limiting bracket is positive: using $\beta_0\le s$ and $\delta\le1/(s+1)$ bounds it below by
$$
       \frac{hs-s-h^2/4}{s+1}>0\qquad(s\ge3).
$$
Hence $\lambda=O_{a,\delta}(1/b)$ in this case.

If $\lambda\ge q$, use $X\le h\tau$ in (3). Expanding with $K\tau=K-z_0-q$ gives
$$
 SK\ \ge\ hq(1-q-z_0)+\beta(\delta_b K-q)+z_0^2.             \tag{5}
$$
When $q\le\delta_b K/2$, this already gives $S\ge\beta\delta_b/2$, impossible. Otherwise $q/K\ge\delta_b/2$. Use (4) and (2) in (5) to obtain
$$
 SK\ \ge\ q\big[h(1-\delta_b)-\beta+\beta j\delta_b\big]
            +z_0(\beta\delta_b-hq)+z_0^2 .
$$
The second term after division by $K$ is bounded below by $-o(1)$, since $z_0/K\le1$, $q\le\delta_b$ and $\beta_0\ge h$. For $j=s+1$ the limit of the first bracket equals $\Phi_s(\delta)/(1+\delta)$, positive by (1). At $\delta=1/(s+1)$ and $j=2$, we have $\beta_0=h$ and the limit is $h\delta>0$. Thus (3) is impossible in this second case.

We have proved $u=b-k=O_{a,\delta}(1)$. The marked first-axis rank $z$ satisfies $k-z\le(a+s-1)k/r=O_a(1)$ as in the nodal factor argument. Hence $m\le L-z=O_{a,\delta}(1)$. But $E/b$ and $c/b$ stay strictly above one, so OLD_CODE_GROWTH.md gives $m=\Omega_{a,\delta}(b^{(a-2)/(a-1)})$. This contradiction proves eventual critical tangent rank. Repeated univariate interpolation of a nonzero full tangent minor of degree at most $2abc$ gives the bounded integer grid. No finite-width completeness or unconditional treatment of $\Phi_s(\delta)\le0$ is claimed.
