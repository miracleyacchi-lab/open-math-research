# Four-node groups and the quadratic-width high-ratio region

**M.** In strict rectangular H3 put $L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ Q=E/L,\ D=c-L$. Then the full actual critical tangent rank and the H3 integer-grid witness hold for
$$
                a\ge130,\qquad b\ge a^2,\qquad
                   D\ge b/3,\qquad Q>a/4 .                      \tag{1}
$$
This has no contact-rank, slack or budget gate. Together with FOLDED_CROSSES ($a\ge26,b\ge a^2,Q\le a/4$), this removes the ratio gate entirely on $a\ge130,b\ge a^2,D\ge b/3$. The near-diagonal region is not assumed here.

Inputs: TORUS §§1–3 for the moving-quotient test, and at 460ee1606f18e241b197b20950df43c90e6314b1 in Friedland/Workstreams/RECT-H3, 2026-12-16/fixed-axis-and-finite-exception-reduction/LINEAR_NODAL.md §§1–2 (specialization and saturation), 2026-12-16/inclusive-boundary-and-narrower-box/EFFECTIVE_FIRST_10000.md §4 (basis gauge), 2026-12-16/linear-outer-width/LINEAR_OUTER.md §1 for the sharper maximal-minor loss, and EXACT_CONTACT_FLAG §3. We use the generic-defect notation of TORUS §1.1 over $\mathbb C$.

## 1. A lossless bound with quadruples of nodes

Assume generic defect. Put
$$
 \phi=Q/a,\qquad \beta=c/b-1,\qquad
 \tfrac14<\phi<\tfrac37,\quad
 \tfrac13<\beta\le 1/\phi-2<2,\quad L/b<1.008 .
$$
Indeed $Q\le ab/(L+c)$ and $D\ge b/3$. Moreover $r/(ab)=1-\phi L/b>1-(3/7)(1+1/130)>.568$.

Take $J=\lfloor Q/4\rfloor$ groups of four nodes, and if $v=\lfloor Q\rfloor-4J\in\{2,3\}$ add one further group of $v$ nodes. Write $s+1$ for a group size, so $1\le s\le3$, and put
$$
 g=\sum s=3J+\max(0,v-1),\quad
 \tfrac34 Q-\tfrac32<g\le\tfrac34 Q,\quad
 N_1=a+g-1 .
$$
There are at most $\lfloor Q\rfloor\le\lfloor r/c\rfloor$ nodes. The polynomial space of degree $\le N_1$ with a common value within each group has dimension $a$ by interpolation, since the number of groups is at most $a$.

Use the specialization of LINEAR_NODAL on these groups. For clarity let $z$ be the common first-mark slice rank of a general *actual* conormal tensor. Then $m\le L-z$ since the pure second arm already tests rank $z$. The closed projective conormal incidence with slice ranks at most $z$ produces a nonzero specialized matrix polynomial of degree at most $N_1$, with saturated factors of rational rank $k$, column degrees $d_i$ and matched row allowances $N_1-d_i$. Write $u=b-k$, $e=\sum d_i$. By the finite interpolation and saturation arguments of LINEAR_NODAL §§1–2,
$$
 k-z\le N_1 k/r<3,\qquad e/k\ge r/b-1,\qquad e/k\ge r/b-u/k .
$$
All degree allowances are at least $\lfloor r/c\rfloor$, so the evaluations at the union of **all** groups are independently free in the factor coefficient space before charging samples.

For a group of $s+1$ nodes having common product rank $k-l_s$ (the index here names a group, allowing repeats of its size), the actual cost in that space is
$$
    s k(b+c-k)+l_s(c-b-(s-1)u)+l_s^2 .
$$
Indeed the saturated left factor is full at each node. Prescribing the right-factor ranks costs $(s+1)l_s(c-k+l_s)$ and equating the products costs $s(k-l_s)(b+c-k+l_s)$ by transitivity on the rank stratum. The costs add. The coefficient count is $k(ac+gc+b)-(c-b)e$ and the free polynomial basis gauge costs at least $k^2$ as in EFFECTIVE_FIRST_10000 §4. In detail, order the $d_i$ and change saturated basis by invertible $P$ with $\deg P_{ij}\le d_j-d_i$ (a negative bound means zero), invertible constant blocks at equal degrees. The inverse has the same bounds by block triangular inversion. The transformations $(U,V)\mapsto(UP,P^{-1}V)$ preserve product, samples and degree bounds, act freely by rational full rank of $U$, and cost $\sum_{ij}(d_j-d_i+1)_+\ge k^2$ by pairing opposite entries. Sample equations cost at least $2kr-N_1k$: a nonzero maximal product minor factors into the two corresponding maximal minors, and the sum of left and right sample rank losses is at most its degree. This is the improved loss in LINEAR_OUTER §1. The conormal scale is an additional dimension. Thus exactly as in that finite count, with the nonnegative critical slack discarded, we have
$$
 (g-1)u+\sum_s\frac{l_s}{k}\bigl(c-b-(s-1)u+l_s\bigr)
       < C b+(c-b)(r/b-e/k),\qquad
 Cb=(a-2)r/b+N_1.                                              \tag{2}
$$
In particular
$$
 Cb\le(1-\phi)a^2+(2.75\phi-1)a,\qquad C<.75 .
$$
For the last bound the expression divided by $a^2$ is decreasing in $\phi$ and at $1/4$ is below $.75$.

For an initial bound each group loses at most $(s-1)u$ in (2). There are at least $J\ge8$ groups. Therefore
$$
     u/b<(C+\beta)/(J-1)<\min(.4,\beta/2)
$$
using $1/3<\beta<2$. Consequently **none** of the grouped correction terms in (2) is negative. Using the other bound for $e/k$ gives
$$
      (g-1-\beta b/k)u<Cb,\qquad
      g-1-\beta b/k>\tfrac34 Q-2.5-\tfrac53\beta .             \tag{3}
$$
This is why the mixed group sizes cause no loss even without any initial bound on the rank at a common node.

## 2. Explicit application of the moving-quotient test

In the following table the first two entries are interval endpoints $l\le\phi\le h$ (notation local to this section). We use $m<Ma$ and $H\le Uam$.
$$
\begin{array}{cc|cc|cc|cc}
 l&h&M&U& n&d & d^n(1-U+.008)M\text{ upper bound}&
                ((l-.008)130)^n/(n!\,130^2)\text{ lower bound}\\ \hline
 .25&.30&6.3&.307&6&1.59&72&79\\
 .30&.35&4.8&.360&6&1.68&70&245\\
 .35&.40&3.9&.417&5&1.85&50&85\\
 .40&3/7&3.3&.452&5&1.95&52&169
\end{array}                                                     \tag{4}
$$

Here are arithmetic details for the contact bounds. From (3) and $m<a+u+2$,
$$
 \frac ma<1+\frac2{130}+
 \frac{1-l+\max(0,2.75h-1)/130}
      {.75l-(2.5+5(1/l-2)/3)/130} .
$$
The four right sides are below $6.28,4.73,3.82,3.21$, respectively. In particular $m\le b-1-\lceil E/(b-1)\rceil+2$, since $E/(b-1)<a$ and $b\ge130a$. The exact flag gives $H\le(Q+L/D)m$. Write $E+\theta=abL/(L+c)$, $0\le\theta<1$. Thus $L/D$ is $x/(1-2x)$ with $x=(E+\theta)/(ab)<1.008h+.000001$, and also $L/D\le3.024$. Hence
$$
 H/(am)\le h+\tfrac1{130}\min\left(3.024,\
       \frac{1.008h+.000001}{1-2(1.008h+.000001)}\right)< U
$$
by substitution in each row.

Take $\rho=\lceil(1-U)am\rceil$. Since $H$ is integral and $H\le Uam$, $H+\rho\le am$, and $\lceil(H+\rho)/a\rceil\le m<b-a$. Thus TORUS §1.1 gives the moving-quotient incidence with $N=r-a$ outside labels and
$$
          \frac{P_*}{\rho b}=\frac{(H+\rho)w}{\rho b}
             \le \frac{1.008}{1-U}.
$$
We have $\rho\le(1-U+.008)Ma^2$, $N/(ab)\ge G=1-1.008h-.0001$ and $q=\lfloor E/b\rfloor\ge(l-.008)a$. The last two columns of (4), by direct rational powers, show
$$
 d^n\rho<\binom{q+n-1}{n},\qquad
      \frac{N-d^n\rho}{ab}\ge G-\frac{d^n(1-U+.008)M}{130}>.10 .
$$
Indeed the binomial is at least $q^n/n!$ and the last expression in the table heading increases when $130$ is replaced by a larger $a$. Also $N>2\rho$.

Finally $H/b\le MU<2$, $(q+1)/a<.441$, $G>.56$. The necessary bound TORUS (2) gives
$$
 d\left[1-\frac{MU}{130(l-.008)}
       -\frac1{.56\cdot130^2}
       -\frac{1+.441\cdot2}{.10\cdot130^2}\right]
                       \le \frac{1.008}{1-U}.
$$
The four left sides exceed $1.489,1.601,1.779,1.889$ respectively; the right sides are below $1.455,1.576,1.730,1.840$. Thus all rows are impossible. This contradicts the genuine defect without assuming any independent choice of the contact plane during specialization.

The full critical tangent minor is a nonzero integer polynomial of degree at most $2abc$ in the labels, so univariate interpolation one coordinate at a time supplies the official bounded integer witness. No sampled rank test was used.
