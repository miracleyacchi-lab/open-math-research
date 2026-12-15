# Near-collapse at the nodes and an absolute outer width

**M.** In the strict long-third H3 problem with $5\le a<1000$, actual full tangent rank and the corresponding integer-grid witness hold whenever
$$
                            b\ge500\,000\,000 .                \tag{1}
$$
The bound is absolute, not an assertion that the smaller finite box has been tested. The two new ingredients are a first-arm count without exact collapse of the node products, and a long constant-size selection with variable multiplicative growth.

Inputs: EFFECTIVE_OUTER §§1–2, ASYMMETRIC_NODAL §§1,3, LINEAR_NODAL, NODAL_GAUGE §§1–3, OLD_CODE_GROWTH §§1–2 and the actual contact identities used there. We need the $b\ge40000a$ linear gap theorem through $c-L\le b/20$, the width-free upper theorem $b\ge(a-1)(E-L)$, and SHARED_SPINE (the first two can here be replaced by any results giving the same strips under (1)).

## 1. Setup

Suppose a generic defect and put
$$
 r=R,\quad A=a-1,\quad d=E-b,\quad \delta=d/b,\quad
 \beta=(c-b)/b,\quad D_0=c-L,\quad \kappa=D_0\delta/(ab).
$$
We have $D_0>b/20$, $\beta>.05$, $r>ab/2$, $\delta>1/(a-1)$, and in particular $\delta>.2$ by SHARED_SPINE for $a\ge7$. More precisely $\delta>1/3$ for $a\ge7$ and $\delta>1/2$ for $a\ge11$. We use the genuine contacts $m,H,w$ with
$$
               m\le L-z,\qquad D_0 H\le(c-w)H\le rm,
$$
where $z$ is the common marked first-slice rank. We will use
$$
 \kappa\ge1/80,\qquad
 \kappa\ge.022\ \ (a\ge100),\qquad
 \kappa\ge.08\ \ (\delta\le1).                               \tag{2}
$$
Indeed $c/L=a/(1+\delta+\theta/b)-1$ for $0\le\theta<1$, so
$\kappa\ge\delta(1/(1+\delta+.001)-2/a)$.
This last function is concave in $\delta$. For the first bound check endpoints $.2,a/4$ and above $a/4$ use $D_0>b/20$. For the second use endpoints $.2,.44a$ and the same argument. For the last use $.2,1$. All endpoint lower bounds follow by substitution at the indicated smallest $a$.

## 2. The finite factor count

Use the one-group nodal specialization of EFFECTIVE_OUTER §2, with
$$
 s=\lfloor r/b\rfloor,\quad t=a-1-s,\quad F=r/b-s,\quad N=a+s-1,
 \quad s\ge\lfloor a/2\rfloor,\quad t\ge1,\quad \delta=t-F.
$$
The matrix polynomial $M=UV$ has rational rank $k>0$, constrained leading column degrees $d_i\ge s$ for $U$ and corresponding row degrees at most $N-d_i$ for $V$. The latter rows and the former columns individually obey the appropriate kernel tests against all sample labels by the saturated factor construction. Use
$$
 K=k/b,\quad u=b-k,\quad\lambda=1-K,\quad y=(s-1)\lambda,\quad
 \Delta=s-1-\beta,\quad C=\frac{(a-2)r/b+2N}{b}.
$$
Write $k-l$ for the common node product rank, $\ell=l/k$, $\tau$ for the proportion of columns of degree $\ge a-1$ and $D$ for the mean of $\min(d_i-s,t)$. The finite count gives
$$
 \ell+\tau\le1,\quad D\ge t\tau,\quad D\ge1-(1-F)/K,\quad
 k-z<4,\quad m<a+u+2,
$$
$$
 \Psi=y(1-\ell-\tau)+\beta(\ell+D-F)+K\ell^2<C
        \le(a^2+2a)/b<.00201 .                               \tag{3}
$$
For $y\le\beta,\ \Delta>0$ we have
$$
 \Psi\ge\Delta\lambda\min(1,(1-F)/K)+y(D-\tau).             \tag{4}
$$
For $y>\beta$ one has the identity
$$
 \Psi=(y-\beta)(1-\ell-\tau)+\beta(1-F+D-\tau)+K\ell^2 .    \tag{5}
$$
All the finite inequalities just recalled are those of EFFECTIVE_OUTER §2, with the actual rather than enlarged error $C$. In particular $C<1.4a^2/b$ (also at $a=5$ by $r<ab$) and $C<1.02a^2/b$ if $a\ge100$.

## 3. The case $t\ge2$: no integrality collapse required

By the ratio formula and $1+\delta>t$,
$$
 \Delta\ge a-t-a/t-a^2/b>.099a
 \quad\text{and}\quad \Delta>.479a\quad(a\ge100).
$$
The estimates follow by concavity in $t$ on $[2,(a-1)/2]$ and substitution at both endpoints. If $y\le\beta$, inequality (4) gives
$$
         \Psi\ge\Delta(1-1/t)\lambda ,
$$
using $y\ge\Delta\lambda$ and $\min(1,(1-F)/K)\ge1-D$. Thus $m<31a$, and $m<5.5a$ for $a\ge100$. In the latter range if also $\beta\le.13$, the exact ceiling gives $r/b\le.531a$, hence $t\ge.459a$ and $C<.571a^2/b$. So then $m<2.3a$.

Suppose $y>\beta$. By (5),
$$
  1-F<C/\beta,\qquad D<2C/\beta\le40C,\qquad
  K\le(1-F)/(1-D)<22C .
$$
In particular $y-\beta=\Delta-(s-1)K>.054a$. Consequently
$$
 1-\ell\le C/(.054a)+D/t<179C/a,\qquad
 D+(s+1)(1-\ell)<219C<1/2,\qquad \ell>.999 ,                \tag{6}
$$
where $\beta t\ge\beta\delta\ge a/80$ by (2).

Let $d_U$ be the number of columns of degree $s$. Since the other columns contribute at least one to the numerator of $D$, $d_U\ge k(1-D)$. The constant linear combinations of rows of $V$ vanishing at all $s+1$ nodes have dimension $d_V\ge k-(s+1)(k-l)$: each node evaluation has rank $k-l$, since $U$ is full at every node. Divide these row combinations by the node polynomial. The resulting rows have degree at most $N-s-(s+1)=t-1\ge1$, are independent over the constants and still satisfy all third-label sample constraints. Both $d_U,d_V$ are positive by (6).

For these columns and divided rows the respective complete vector-polynomial test spaces have dimensions
$$
           D_b=(s+1)b-r=(1-F)b,\qquad D_c=tc-r .
$$
This uses generic sample independence and their nonzero dimensions just proved. Since $r/b+r/c\ge a(b+c)/(L+c)$, we have $D_c\le(1-F)c+a^2$. In particular $2D_b<b,\ 2D_c<c$ by (3) and (5). For each sample $T_i$ and a common further general point $\xi$, both evaluations of each complete test space are injective with disjoint images by the two-point interpolation of ASYMMETRIC_NODAL §3. That interpolation needs only degrees at least one and a spare coordinate beyond the $2D_b$ or $2D_c$ paired ones, as here.

Project $U(\xi)$ modulo the column image of $U(T_i)$. The projected rank is at least $2d_U-k$, because the minimal columns at the two points together have dimension $2d_U$. Similarly, modulo the row space of $V(T_i)$ the row rank of $V(\xi)$ is at least $2d_V-k$; dividing by the node polynomial only multiplied each of the corresponding evaluations by a nonzero scalar. Thus by Sylvester's rank inequality the pairing induced by $M(\xi)$ on the two sample kernel spaces has rank at least
$$
                         2d_U+2d_V-3k>0                       \tag{7}
$$
by (6).

In the original factor incidence count, first restrict to the nonzero compressed pairings (7) at every sample. This restriction concerns only the factors and points, is invariant under the factor gauge and is necessary on the dominant stratum by the preceding generic evaluation argument. With these factors fixed, each independent pair of labels $y_i,z_i$ already obeys $y_i^{\mathsf t}U(T_i)=0,\ V(T_i)z_i=0$. The true first-arm equation $y_i^{\mathsf t}M(\xi)z_i=0$ now costs at least one additional dimension per sample. We have not assigned any extra cost to the test spaces used to infer (7). Thus the same incidence calculation giving (3), with $r$ more sample conditions and division by $kb$, gives
$$
                      K\ell^2+r/(kb)\le\Psi+r/(kb)<C .
$$
This would imply $2\ell\sqrt r<Cb$ by AM–GM. Yet
$$
     Cb/\sqrt r\le \sqrt{a^3/b}+4\sqrt{2a/b}<1.43
$$
by (1), $r>ab/2$ and $a<1000$. This contradicts (6). This argument does not require $l=k$ or all column degrees to equal $s$.

## 4. The case $t=1$

Now $s=a-2,\ 1-F=\delta$. Equation (5) excludes $y>\beta$ by $\beta\delta\ge a/80$. We have
$$
 \Delta\ge ((a-1)\delta-1)/(1+\delta)-a^2/b.
$$
If $\Delta\ge.02a$, then (4) gives $\Psi\ge.02a\delta\lambda$, so $m<352a$. If $a\ge7$ then $\Delta>.10a,\ \delta>1/3$, so $m<44a$; for $a\ge100$ we have $\Delta>.32a,\ \delta>1/2$, so $m<7.5a$.

If $\Delta<.02a$, then $a=5,6$, and the preceding inequality gives $.2<\delta<.29$. Put $h=s-1$; then $h-.12<\beta<h+.001$ by $\delta>1/(a-1)$ and the ratio formula. Use exactly the finite gauge score $S<C$ and notation $q=K(1-\ell-\tau)$, $z_0=l/b$ of NODAL_GAUGE (2)–(5), with $j=2$ allowed by $2\delta<1$. When $\lambda<q$, that calculation gives
$$
 SK\ge\lambda[h(1-\delta)-\beta\delta-h^2\delta/4]\ge.5\lambda
$$
by substitution of $h=2,3$, so $u<2.8a^2$ and $m<44a$. When $\lambda\ge q$ and $q\le\delta K/2$ we get $S\ge\beta\delta/2>C$. Otherwise the disjoint-image estimate gives
$$
 SK\ge q[h(1-\delta)-\beta+2\beta\delta]
                       +z_0(\beta\delta-hq)+z_0^2.
$$
The bracket is at least $h\delta-.001$, and $q\le\delta$, so $S\ge\delta[(h\delta-.001)/2-.12]>.015>C$. This finishes the small-axis cases without an asymptotic assumption.

## 5. The old code forces a larger contact

If $H>b/8$, then $m>D_0/(8a)>b/(160a)$. This contradicts all the preceding bounds for $a<100$ (use $352a$ only for $a=5,6$). For $a\ge100$ and $\beta\le.13$, we must have $t\ge2$ by $r/b\le.531a$, so $m<2.3a$, also impossible. For $a\ge100$ and $\beta>.13$ use $D_0>.129b$ and $m<7.5a$, again impossible.

Thus take $H\le b/8$ and fix $\rho=187\,500\,000\le3b/8$. The selection conditions in OLD_CODE_GROWTH hold with $a\rho$ replacing $2\rho$ in the outside-label count, since $r-H-\rho>(a-1)b/2\ge a\rho$. If $\binom{n+a-1}{a-1}\ge a\rho$, its proof gives the stronger inequality
$$
  \rho(b-1)+\lfloor d/A\rfloor\rho(a^{1/n}-1)
                 \le (H+\rho)w+\rho H .
$$
Indeed the only change to §2 there is that the two lower bounds on the dimension of the monomial growth space are now both at least $a\dim W_0$, so the multiplicative growth ratio is at least $a^{1/n}$.

Use the following rows. Both $\binom{n+a-1}{a-1}/a$ and $a^{1/n}$ are nondecreasing in $a$; the two inequalities $\binom{n+a-1}{a-1}\ge a\rho,\ (1+\gamma)^n<a$ need only be checked at the left endpoint, by raising rational numbers to the indicated integer powers.
$$
\begin{array}{c|r|r}
 a & n & \gamma\\ \hline
 5\ldots10 &400&.004\\
 11\ldots49&34&.070\\
 50\ldots99&11&.420\\
 100\ldots499&8&.770\\
 500\ldots999&5&2.450
\end{array}
$$
Since $\lfloor d/A\rfloor\ge d/a$ by $d>.2b$, $w\le L$ and $L+\rho\le1.376b$, this gives
$$
  H>136\,000\,000\,\delta\gamma/a-a,\qquad
  m>136\,000\,000\,\kappa\gamma/a-a .
$$
Here we used $D_0/b<a$ and $m\ge D_0H/(ab)$. These exceed the previously obtained contact bounds: explicitly, if $m<M_*a$, the required contradiction is
$136\,000\,000\,\kappa\gamma>(M_*+1)a^2$.
For $a\le99$ use $\kappa\ge1/80,\ M_*=44$ at the right endpoint of each row, except for $a=5,6,\ t=1$ where $\kappa\ge.08,\ M_*=352$. For $a\ge100$ use $\kappa\ge.022,\ M_*=5.5$ if $t\ge2$, and $\kappa\ge.08,\ M_*=7.5$ otherwise. Direct substitution at the two larger right endpoints proves both inequalities.

Thus no generic tangent defect remains under (1). A nonzero full minor of the actual tangent matrix has degree at most $2abc$; repeated one-variable interpolation gives the required witness on $\{0,\ldots,2abc\}$. This proof uses no finite rank experiments and does not settle all smaller widths.
