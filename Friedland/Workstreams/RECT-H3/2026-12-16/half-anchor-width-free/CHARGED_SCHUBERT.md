# Charging the moving support and crossing the three-label seam

**M+C.** Put $n=a-2,\ f=E-L,\ d=E-b=f+n$. In the strict long-third problem the full genuine critical tangent rank, and hence the bounded integer-grid witness, hold for
$$
          5\le a\le10,\qquad b\ge 2d+\max(a,6).             \tag{A}
$$
Together with SHARED_SPINE, for $a\ge11$ already $b\ge2d$ suffices. We use TWO_FREE_OFFSETS and SHARED_SPINE for $b\ge3d$, and the archived $f\le9$ closure. The only finite genuine rank tests needed in this manuscript are the four explicitly listed triples at the end; they require the accompanying certificate replay. These results are not an unrestricted proof for smaller $b$ at fixed $d$.

## 1. A sharper movement–Schubert bound

Suppose there is a genuine defect and $c>E>L$. All supports have $p<c$. Use the proper-support notation of FULL_MULTIBATCH §4: $P\subset V^*$, $p=\dim P$, $H=E-p$, $T_i\subset V$ the projected pair tangents of dimension $L$, $K_i=T_i^\perp$, $s=\dim(P\cap K_i)$, $w=p-s$, $m+j=L-w$, $\nu>0$ the generic conormal dimension. Suppose $k$ of these **full** tangent tests dominate the product of the $k$ Grassmannians up to a common quotient basis.

A necessary condition, strengthening the usual Schubert count, is
$$
   k(L-w)s+\max(0,1+rw-cp)\ \le\ pH.                        \tag{1}
$$
Indeed fix the generic pair marks and vary only the Gale matrix $\Gamma$ and the kernel tuple $(F_i)$. The differential of the map to the support $P$ has rank
$$
         D=\nu+(r-c)p-rs=\nu+rw-cp .
$$
This is precisely the lift space modulo its fixed-support kernel in 2026-12-15/uniform-gale-rank-four-exclusion/HIGHER_RANK.md: all lifts $X$ with $\Gamma X\in P^{r-c}$ are realized by varying $\Gamma$ and the kernel section on the constant-rank open, and induce $U(F_i)=X_i\bmod P$. The lift space has dimension $\nu+(r-c)p$ and the kernel has dimension $rs$. In particular the image has dimension at least $D$ by the differential rank theorem on that smooth open. The pair marks and $K_i$ have stayed fixed, and the nearby supports still meet each $K_i$ in dimension $s$. On the other hand the incidence over a general $k$-tuple of full planes has fibre dimension at most $pH-k(L-w)s$: for fixed support the $k$ conditions have codimension $k(L-w)s$, then use the generic fibre theorem (or the incidence is not dominant). This generic upper bound transfers by the assumed dominance and basis invariance. Comparing gives (1).

Put
$$
 u=f/L,\quad Q=1+u,\quad\alpha=1-L/c,\quad
 \gamma=c/L,\quad x=w/L,\quad y=s/w.
$$
Here $0<x<1$, $y>0$. A convenient consequence is
$$
             k<\max\{Q+1/(\alpha u),\ Q^2/u\}.                \tag{2}
$$
For $y\ge u$ the original Schubert bound gives
$$
 k\le\frac{(1+y)(Q-x(1+y))}{(1-x)y}\le Q^2/u .
$$
The second inequality is strict for $y>u$, and at $y=u$ the correction in (1) is positive because $r\ge cQ$. For $y<u$ use (1) with $\nu>0$, $r\ge cQ$:
$$
 \begin{aligned}
 k&<\frac{(1+y)(Q-x(1+y))+\gamma(y-u)}{(1-x)y}\\
  &=\frac{(1+y)^2}{y}+
                \frac{(u-y)(1+y-\gamma)}{(1-x)y}
    \le Q+\gamma+\frac{Q-\gamma u}{y}.
 \end{aligned}
$$
The last comparison replaces $x$ by zero since $\gamma>Q$. The proper-support movement estimate of FULL_MULTIBATCH §4 gives $y>u\alpha/(1-w/c)\ge u\alpha$. Bounding the last expression by the larger of its values at $u\alpha,u$ proves (2).

For the finite arithmetic we also retain
$$
     1\le w<L,\qquad
     f\ge s\ge \max\left(1,f-\left\lfloor
       \frac{(r-c)(L-w)-\sigma-1}{c-w}\right\rfloor\right).    \tag{3}
$$
Indeed $H-m=f-s+j$, and the genuine movement inequality
$(c-w)(H-m)\le (r-c)m-\sigma-1$ applies with $m\le L-w$. Conversely no sufficiency is claimed for these tests.

## 2. Seven full marks for five rows

Here $a=5$ and $f\ge10$. We prove a further generic full tangent realization when
$$
               b\ge2d+7,\qquad 2b\ge5f+14 .                  \tag{4}
$$
Use the notation and genuine scalar construction of TWO_FREE_OFFSETS §1 with sizes $(3,2,2)$, $k=7$, $b_0=b-7$. If $b_0\ge3f$ the earlier proof applies outright: $r_1\le d$, $r_2=r_3\le d-f=3$, hence each opposite sum is at most $2d$. All $2r_g\le t_g f$ hold. Thus assume $b_0<3f$, and put
$$
        e=3f-b_0>0,\qquad r_*=d+2f-b_0=e+3.
$$
By (4), $b_0\ge2d$ and $e+r_*\le d$.

Use the first batch's balanced shifts with lengths at least two and common-$P$ companion. The **three full** $d$-planes $\bar H_i$ in $V_0^*$ are jointly direct by the Vandermonde vectors of lengths $h_v+1\ge3$ in the output. There is no need for their hats to be jointly direct. They can thus be made arbitrary generic full planes by one common output change on $V_0$, before naming the core splitting $V_0=Y_0\oplus D$. Equivalently build the first shift and companion in their own coordinates, later allowing an arbitrary common isomorphism of the full core target. The two other batches in those coordinates dominate arbitrary generic full $d$-plane tuples for fixed $P$ by SHARED_SPINE §1 since $2d\le b_0$. Thus the **joint** planes are generic when both choices are made; this is a dense irreducible family. In the private core coordinates choose generic $f$-subplanes inside the $\bar H_i$. In the first batch their hats span $Y_0^*$: by Vandermonde any $u$ restricted $d$-planes span $\min(ud,b_0)$, and one can select $b_0$ independent representatives, with at most $f$ in each plane, since $b_0<3f$ and $2d\le b_0$. Their full subplanes sum directly. Every individual $C_j=\widehat H_j$ remains disjoint from $\operatorname{row}P$. All scalar graph lifts are free.

At a label of the first batch, the own equations in TWO_FREE_OFFSETS (2) still admit arbitrary right sides because the full subplanes are direct. They leave $z_D$ in an affine subspace of codimension $e$ in $D$, with $z_Y$ determined affinely there. Indeed the projection onto the equation list from $Y_0$ has rank $b_0$, whereas the whole list has rank $3f$. Each opposite batch gives $r_*$ compatibility rows as in (6) there. Their coefficients on $(v,z_D)$ are jointly generic by the same independent weighted-lift argument, since $r_*\le f$ and each size-two batch is generic independently of the first. They remain solvable because $2r_*+e\le2d$.

Now take a label $j$ in a size-two batch $h$. Its own equations impose $2f$ independent conditions, with arbitrary $z_D$ possible. The other size-two batch still contributes $r_*$ freely positioned coefficient rows. We first handle the first batch, for which the hats are no longer direct. Write $A'=\bigoplus_{i\text{ in first}}\bar K_i\subset V_0^*$ and let $\Lambda$ act on these three direct summands by the distinct scalars $\lambda_i-\mu_{p_1}$. Instead of comparing (4)–(5) of TWO_FREE_OFFSETS just on the hat intersection, compare on the full relation space
$$
 \mathcal R=\{(\phi,\psi)\in\bar H_j\oplus A':\widehat\phi=\widehat\psi\}.
$$
Its dimension is $d+e$ since the first hats span $Y_0^*$. Each comparison has coefficient on $v$ equal, up to sign, to the $D^*$ component of $\phi-\psi$, and coefficient on $z$ equal up to sign to $\Lambda\psi$; the right sides are fixed as before. The kernel of the map from comparisons to their $v$ coefficients consists of $\phi=\psi\in W'=\bar H_j\cap A'$, of dimension $e$ since $\bar H_j$ is generic with respect to the fixed first batch. Thus the $v$-part has rank $d$.

The remaining $e$ rows are independent on the free $z$ directions after the own equations. Indeed $W'$ is a general $e$-plane in $A'$, so the same disjoint weighted-pairs argument gives $\Lambda W'\cap W'=0$ by $2e\le3f$. As $\Lambda W'\subset A'$, it misses $\bar H_j$ too. The second own-batch $\bar H$ plane is generic jointly with $\bar H_j$ and relative to $A'$, so their sum still misses $\Lambda W'$, since $2d+e\le b_0+d$. This proves the claimed independence even modulo the own $\bar K_i$. Thus the first-batch comparison map has rank $d+e$ on the space with the own equations imposed.

Finally the remaining size-two batch adds $r_*$ generic coefficient rows on $(v,z_D)$. Before the first-batch comparison, projection to $(v,z_D)$ was onto the $2d$ coordinates. On its homogeneous kernel after that comparison the projected dimension is therefore at least $2d-(d+e)\ge r_*$. The new rows still give surjectivity by genericity. This reasoning may fix all first and own data first, since the last batch lifts are freely generic over them. All assertions are rank opens in the common irreducible parameter space, and for each choice of label the proof used only a one-label witness. Hence all labels are simultaneously covered. The companion, difference radials, and verification of both full arms in TWO_FREE_OFFSETS now apply verbatim.

## 3. Choosing the test count and closing the strip

It remains to handle $f\ge10$ and $2d+\max(a,6)\le b<3d$. Here $c/L>a/(1+\delta+1/b)-1$ and $c>E$. Choose:

* For $a=5$, use $k=7$ when (4) holds and $k=6$ otherwise. The latter uses $(2,2,2)$ in TWO_FREE_OFFSETS: $b_0\ge2d$, $r_g\le2f-d\le f$.
* For $6\le a\le10$ use $k=n+3$ if $b\ge2d+n+3$ and $3(d+2f-b+n+3)\le2d$; otherwise use $k=n+2$. Take $k-n$ batches of size two and the others of size one. In both cases $b_0\ge2d$, the size-one compatibility rows vanish and the size-two counts are at most $f$ each. For three size-two batches their total is at most $2d$ by the displayed test, and for two it is automatic. These are precisely sufficient for TWO_FREE_OFFSETS (1).

For $f\ge100$, $u<1/2$, and $\alpha>.565$ at $a=5$, $\alpha>.66$ otherwise. At $a=5,\ k=7$ we have $u>100/312$ since $b<3d$. At $a\ge6,\ k\ge7$ use $u>100/332$ instead. If $k=6$, then $u>100/260$ in either case: for $a=5$ failure of (4) gives $b< (5f+14)/2$ or $b<2d+7$; for $a=6$ the corresponding strict upper bounds are $(7f+25)/3$ or $2d+7$. Both functions on the right of (2) decrease for $0<u<1/2$ at fixed $\alpha$, and each of the three lower-end substitutions contradicts (2).

**C.** When $10\le f<100$, the accompanying scalar replay uses the full critical intervals and (1)–(3). It leaves exactly
$$
           (5,32,89),\quad(5,34,94),\quad(6,34,123),\quad(6,36,129).
$$
These are covered by the separate actual pair/Gale certificates, not by extrapolating the scalar tests. The full critical tangent minors obtained in characteristic zero or lifted from the certificates give the bounded grid witness by coordinatewise interpolation.
