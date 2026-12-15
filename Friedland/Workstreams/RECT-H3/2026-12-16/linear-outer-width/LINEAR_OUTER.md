# Charging a space of first-arm equations at a nearly collapsed node product

**M.** In strict rectangular H3 the actual critical tangent rank is full for
$$
                              b\ge40000a.                       \tag{1}
$$
There is no further ratio, support, parity or slack condition. In conjunction with the first-axis theorem this leaves only $5\le a\le999$ and $a\le b<40000a$ before applying the other gates.

All dependencies are under Friedland/Workstreams/RECT-H3 at 3036d9ffe739d6f428cc646b8c8020516dc39e04. Use the reductions in 2026-12-16/small-axis-and-width-free-reductions/PROOF.md including $\delta\le1/3$ for all $a\ge5$, $\delta\le1/2$ for $a\ge11$, and the near-diagonal strip of width $b/5$ under (1). Further inputs are LINEAR_NODAL §§1–3, ASYMMETRIC_NODAL §§1,3, NODAL_GAUGE §§1–3, OLD_CODE_GROWTH §§1–2, EFFECTIVE_OUTER §2, CONTACT_FLAG, EXACT_CONTACT_FLAG §3 and their genuine contact dependencies. Only the finite inequalities, not unstated asymptotic thresholds, are used.

## 1. The finite nodal score

Assume generic defect. By the cited reductions we may take
$$
 5\le a<1000,\quad L=a+b-2,\quad D_0=c-L>b/5,\quad
 r=R,\quad E=ab-r,\quad d=E-b,\quad \delta=d/b>1/3,
 \quad \beta=(c-b)/b>.2 .
$$
Also $\delta>1/2$ if $a\ge11$. Put $Q=E/L\le1+\delta<a/2$. We have
$$
 c/L=a/(1+\delta+\theta/b)-1,\quad 0\le\theta<1,\qquad
 r/b>.545a,\quad \left|\beta-\left(\frac a{1+\delta}-2\right)\right|\le a^2/b .
                                                               \tag{2}
$$
Indeed $L/b<1.000025$, $c/b>1.2$ and $r/b\ge ac/(L+c)$; for the last bound the positive error is at most $(a-2)(a-1)/b$ and the negative error at most $a/b$. Write $m,H,w$ for the genuine contact parameters and $z$ for the common rank of a marked first-axis slice, so $m\le L-z$.

Use exactly the one-group specialization of ASYMMETRIC_NODAL with
$$
 s=\lfloor r/b\rfloor,\quad t=a-1-s,\quad F=r/b-s,\quad N=a+s-1,
 \quad s\ge\lfloor a/2\rfloor,\quad t\ge1,\quad \delta=t-F.
$$
Here $t$ denotes a nodal degree parameter only. There are $s+1$ nodes at which the degree-$N$ matrix polynomial $M$ has a common value, and $r$ distinct sample parameters $T_i$ off the nodes. The saturated factorization $M=UV$ has rational rank $k>0$, column degrees $d_j\ge s$ for $U$, and corresponding row degrees at most $N-d_j$ for $V$. The sample constraints include $y_i^{\mathsf t}U(T_i)=0$, $V(T_i)z_i=0$ for the two free vector labels $y_i,z_i$, also at rank drops. The actual first arm imposes $y_i^{\mathsf t}M(\xi)z_i=0$ at **every** parameter $\xi$.

Put
$$
 K=k/b,\quad u=b-k,\quad\lambda=1-K,\quad y=(s-1)\lambda,\quad
 \Delta=s-1-\beta,\qquad C=\frac{(a-2)r/b+N}{b}<\frac{a^2}{b}\le\frac a{40000}.
$$
Let $k-l$ be the common node product rank, $\ell=l/k$, $\tau$ the proportion of $d_j\ge a-1$, and $D$ the mean of $\min(d_j-s,t)$. We recall the finite inequalities from EFFECTIVE_OUTER §2:
$$
 \ell+\tau\le1,\quad D\ge t\tau,\quad D\ge1-(1-F)/K,\quad
 k-z<4,\quad m<a+u+2,
$$
$$
 \Psi=y(1-\ell-\tau)+\beta(\ell+D-F)+K\ell^2<C .                \tag{3}
$$
There is one improvement in the error term: it is $N$ rather than $2N$ in the numerator of $C$. In fact any nonzero $k$-minor of $M$ is exactly the product of the corresponding maximal minors of $U$ and $V$. Its order at $T_i$ is at least
$(k-\operatorname{rank}U(T_i))+(k-\operatorname{rank}V(T_i))$.
Summing gives at most $Nk$. The sample cost is thus at least $2kr-Nk$ rather than $2k(r-N)$. This applies also to the unrelaxed gauge inequality of NODAL_GAUGE. All score inequalities divide the dimension count by $kb$; an additional cost $P$ contributes $P/(kb)$ on the left.

When $y\le\beta$ and $\Delta>0$ we have
$$
 \Psi\ge\Delta\lambda\min(1,(1-F)/K)+y(D-\tau).                \tag{4}
$$
For $y>\beta$ use
$$
 \Psi=(y-\beta)(1-\ell-\tau)+\beta(1-F+D-\tau)+K\ell^2 .      \tag{5}
$$

## 2. Quantitative near-collapse if $y>\beta$

Suppose $y>\beta$. Then $t\ne1$, since otherwise (5) gives $\Psi\ge\beta(1-F)=\beta\delta>.2/3>C$. Throughout $t\ge2$, we have
$$
 \Delta\ge a-t-a/t-a^2/b\ge a/2-2-a^2/b                      \tag{6}
$$
by $1+\delta>t$ and concavity in $2\le t\le(a-1)/2$. Also
$1-F+D-\tau\ge K(1-D)+(1-1/t)D$ and it is at least $1-1/t$ for $D\ge1$. Thus
$$
 1-F<C/\beta,\qquad K<C/\beta<.125,\qquad
 1-\ell\le \frac C{y-\beta}+\frac C{\beta(t-1)} .             \tag{7}
$$
Here the first two bounds use $C/\beta<1/2$, and the last uses $D-\tau\ge(t-1)\tau$.

For $a<100$, we have $C<.0025$ and $y-\beta=\Delta-(s-1)K>.086a$. Also $\beta(t-1)\ge a/40$: we have $t-1\ge\delta/2$ and $\beta\delta/a\ge1/20$. For the latter use $\beta>.2$ when $\delta\ge a/4$, and otherwise the concave lower bound $\delta(1/(1+\delta+.001)-2/a)$ from (2), checking $1,a/4$. For $a\ge100$, (6) gives $y-\beta>.354a$. Here $\beta(t-1)\ge.075a$: for $\delta\ge.4a$ use $t-1\ge.39a$ and otherwise check the same concave lower bound at $1,.4a$ to get $\beta\delta/a\ge.15$. Thus (7) gives
$$
 a(1-\ell)<.1291\ \ (a<100),\qquad
 a(1-\ell)<.405\ \ (a\ge100),\qquad
 \ell>.97,\quad k<1.07a^2 .                                \tag{8}
$$
Indeed $K\ell^2<C$ and $.025(1/.354+1/.075)<.405$.

## 3. A whole space of compressed first-arm equations

Let $W$ consist of constant row vectors in $\mathbf C^{1\times k}$ killing $V$ at all $s+1$ nodes. Each such evaluation has rank $k-l$ since $U$ has full rank at the nodes. Thus
$$
                    d_V:=\dim W\ge k-(s+1)(k-l)>.595k .       \tag{9}
$$
Divide the combinations $WV(T)$ by the node polynomial. The resulting $d_V$ independent rows have degree at most $N-s-(s+1)=t-1\ge1$ and still satisfy every third-label sample constraint. The full space of possible rows has dimension $D_c=tc-r>0$ by generic sample interpolation. As $r/b+r/c\ge a(b+c)/(L+c)$,
$$
                  D_c\le(1-F)c+a^2<.15c .
$$

Choose
$$
        q=\lfloor 2Ck/a\rfloor+1,\qquad
        1\le q\le s,\qquad q-1<k/20000 .                     \tag{10}
$$
For the middle bound use $k<1.07a^2$, $C<.025$, $s\ge\lfloor a/2\rfloor$. Fix $q$ distinct general parameters $\xi_j$ off the samples and nodes. We require the following **pairwise** open property only: for each sample $T_i$ and each $\xi_j$, the full degree-$(t-1)$ test space evaluates injectively at both points with disjoint images. This is precisely the two-point interpolation of ASYMMETRIC_NODAL §3; it uses $2D_c<c$ and degree at least one. Intersect the finitely many opens. No directness across all $q$ evaluation spaces is assumed.

Consequently, modulo the row space of $V(T_i)$ the image of $WV(\xi_j)$ has dimension at least $2d_V-k>.19k$. Indeed its two evaluations together span $2d_V$ dimensions and the sample row space has dimension at most $k$. Dividing out the node polynomial did not change these spans.

At sample $i$ put
$$
 A_i=\{y':(y')^{\mathsf t}U(T_i)=0\},\qquad
 B_i=\{z':V(T_i)z'=0\}.
$$
We claim a dominant stratum must have, for each $i$,
$$
 \operatorname{rank}\left(\left.\sum_{j=1}^{q}\omega_jM(\xi_j)
                 \right|_{A_i\times B_i}\right)\ge q
       \quad\text{for all nonzero }\omega\in\mathbf C^q .     \tag{11}
$$

To prove this, count **before** charging sample conditions, retaining the necessary projection-rank property of $WV(\xi_j)$ just proved. Fix $V$ and, for the one sample being tested, fix $U(T_i)$ in the factor space with its node conditions. Prior to rank opens the constraints on the coefficients of $U$ are affine linear: the degree upper bounds, node product equalities and fixed sample value. In this affine space we may add arbitrary degree-$\le s$ matrices to $U$ whose rows lie in $W$ and whose value at $T_i$ is zero. Indeed they preserve the node products, and every column allowance $d_j$ is at least $s$. By $q\le s$ their values at the $\xi_j$ are freely assignable row-by-row in $W$. This only uses ambient coefficient freedom before the sample tests; one does not assume that such variations preserve a prescribed list of free sample labels.

For fixed projective $\omega$, vary only at an active $\xi_j$. On $A_i\times B_i$ the possible increments then fill the product of $A_i^*$ with the restricted space of rows $WV(\xi_j)|_{B_i}$ of dimension $r_0>.19k$. On restricting the second input further to an $r_0$-plane paired perfectly with those rows we thus have an arbitrary matrix of size $\dim A_i$ by $r_0$. Rank below $q$ costs at least
$$
          (b-k-q+1)(r_0-q+1)
$$
by the elementary determinantal dimension formula. Allowing $\omega$ back costs at most $q-1$. The net extra cost exceeds $.16bk$ by $K<.125$ and (10). This bound is uniform in the fixed values just sliced over, so applies in addition to the original node cost. More explicitly the affine fibres over $U(T_i)$ are parallel for fixed $V$; restricting those fibres by rank opens cannot increase their dimension. One may take the union over the finitely many samples. The subsequent ordinary sample cost $2kr-Nk$ remains valid for every factor pair of rational rank $k$. The gauge subtraction is also unchanged: failure of (11) depends only on the product and the sample kernel spaces, invariant under the unimodular factor gauge. At generic label data every gauge representative satisfies the projection-rank lower bound, by the same two-point argument and (9).

Such a loss would force $\Psi+.16<C$, impossible by (5). This proves (11) for a dominant stratum. The only openness of sample data used before charging their dimensions was to infer a necessary property of the coefficient factors; no dimension discount for those data was taken.

We record why (11) costs at least $q$ further conditions per sample. On vector spaces $A',B'$ let $q$ bilinear forms have every nonzero combination of rank at least $q$. For a fixed first vector let $h$ be the rank of the $q$ resulting functionals on $B'$. If $h=q$, the second vector costs $q$ conditions. If $h<q$, the first vectors of this stratum admit a projective $(q-h-1)$-space of combinations annihilating them. The incidence with a projective combination has dimension at most $\dim A'-q+(q-1)$ by the minimum-rank hypothesis. Thus the first vectors cost at least $q-h$ dimensions, and the second vectors cost $h$ more. This proves the bound on all strata.

Apply this to (11). For fixed factors the labels of different samples are separate. Their genuine first-arm equations at the $\xi_j$ now give
$$
                       \Psi+\frac{rq}{kb}<C,
$$
which is impossible by (5), (10) and $r>ab/2$. Thus $y>\beta$ is completely excluded under (1).

## 4. Bounding the genuine contact dimension

We are left with $y\le\beta$. For $t\ge2$ apply (4) and (6):
$$
 \Psi\ge \Delta(1-1/t)\lambda,\qquad
 m<a+2+\frac{2a^2}{a/2-2-a^2/b}.                             \tag{12}
$$
Indeed $\min(1,(1-F)/K)\ge1-D$, $y\ge\Delta\lambda$ and $D-\tau\ge(1-1/t)D$. At $a=5$ we have $t=2$, $s=2$, $Cb<15$ and $\beta<.5001$ by (2), giving the sharper
$$
                   m<7+30/(1-\beta)\qquad(a=5,\ t=2).        \tag{13}
$$

Suppose $t=1$, so $s=a-2,\ 1-F=\delta$. Write $h=a-3$. We claim
$$
               \lambda< 6.01 C/h,\qquad m<a+2+6.01Cb/h .    \tag{14}
$$
For $\delta\ge1/2$, (2) gives $\Delta=h-\beta\ge h/3-a^2/b$. Then (4) gives the claim since $\Psi\ge\Delta\delta\lambda$, and $a^2/b\le a/40000\le h/16000$.

For $1/3<\delta<1/2$ use the finite sharpened gauge of NODAL_GAUGE (2)–(5), with local variables $q_0=K(1-\ell-\tau)$ and $z_0=l/b$, unrelated to (10). In particular $q_0+z_0\le\delta$ and $K\ge2q_0+z_0$ by the two-node disjoint-image lemma there. Its unrelaxed score $S$ satisfies $S<C$. If $\lambda<q_0$, dropping the nonnegative excess term gives
$$
 SK\ge h\lambda(K-z_0)-\beta\delta\lambda+z_0^2
   \ge\lambda[h(1-\delta)-\beta\delta],
$$
using $K-z_0=1-\lambda-z_0\ge1-\delta$. By (2) the bracket is at least $h/6-a^2/b$: replace $\beta$ by $a/(1+\delta)-2$ up to this error and minimize the decreasing expression $h-(a-5)\delta-a\delta/(1+\delta)$ at $1/2$. This proves (14).

When $\lambda\ge q_0$, the same gauge score gives
$$
 SK\ge h q_0(1-q_0-z_0)+\beta(\delta K-q_0)+z_0^2 .
$$
If $q_0\le\delta K/2$, then $S\ge\beta\delta/2>.2/6>C$. Otherwise, using $K\ge2q_0+z_0$,
$$
 SK\ge q_0[h(1-\delta)-\beta+2\beta\delta]
           +z_0(\beta\delta-hq_0)+z_0^2 .
$$
Here $.666h<\beta<h$ by (2). The first bracket is at least $h\delta$. If the second term is negative then $q_0>.666\delta$ and $z_0/K\le(\delta-q_0)/(2q_0)<.251$. Thus in either case
$$
 S\ge h\delta(\delta/2-.251\cdot.334)>.05>C,
$$
impossible. This proves (14). In particular for $a=5$, $Cb<18$ gives $m<61.1$.

Here are convenient upper bounds $m<M_* a$ from (12)–(14), by substitution at the left endpoint of each interval using $a/b\le1/40000$:
$$
\begin{array}{c|rrrrrr}
 a &5&6&7\ldots10&11\ldots25&26\ldots99&100\ldots999\\ \hline
 M_* &14&14&12&10&8&7.3
\end{array}
$$
In particular $m\le b-1-\lceil E/(b-1)\rceil+2$. The zero-loss inequality of EXACT_CONTACT_FLAG §3 consequently gives
$$
               H\le (Q+L/D_0)m\le(1+\delta+L/D_0)m .         \tag{15}
$$
Since $L/D_0<5.001$, $Q<a/2$, these bounds give $H<b/40$ for $a<100$ and $H<b/10$ otherwise.

## 5. Variable multiplicative growth at the old labels

Choose $\rho=17800a$ for $a<100$, and $\rho=16000a$ otherwise. Then $H+\rho\le\lfloor b/2\rfloor$; also $r-H-\rho\ge a\rho$, since $r>.545ab$ and $\rho\le.445b$. Apply OLD_CODE_GROWTH §§1–2 with growth factor $a$ in place of two. Explicitly, for any $n$ with $\binom{n+a-1}{a-1}\ge a\rho$ the identical argument gives
$$
  \rho(b-1)+\lfloor d/(a-1)\rfloor\rho(a^{1/n}-1)
                    \le (H+\rho)w+\rho H .
$$
The only change is that both lower bounds for the monomial-growth space in §2 there are at least $a\dim W_0$, since the outside code has at least $a\rho$ labels.

Use this table of $n$ and lower bounds $\gamma<a^{1/n}-1$ and $G<\rho\gamma/[a(1+(a-2+\rho)/b)]$:
$$
\begin{array}{c|r|r|r}
 a& n&\gamma&G\\ \hline
 5&55&.0296&364\\
 6&36&.050&615\\
 7\ldots10&27&.074&911\\
 11\ldots25&15&.170&2094\\
 26\ldots99&8&.500&6159\\
 100\ldots499&6&1.15&13140\\
 500\ldots999&5&2.45&27999
\end{array}
$$
For a direct arithmetic check, $\binom{n+a-1}{n}/a^2$ is increasing in $a$ for $n\ge3$ since the next ratio is $a(a+n)/(a+1)^2>1$. Thus check the binomial and $(1+\gamma)^n<a$ at the left endpoint only. For $G$ use $(a-2)/b<.000025$ and $\rho/b\le.445,.4$ respectively.

Now $\lfloor d/(a-1)\rfloor\ge d/a$ since $d>b/3$ and $b\ge40000a>a(a-1)$. With $w\le L$ and $\rho/(L+\rho)<1/3$, the growth inequality and (15) imply
$$
           H>G\delta-a/3,\qquad
           m>\frac{G-a}{1+(1+L/D_0)/\delta}.                 \tag{16}
$$
For $6\le a<100$ the last denominator is at most $7.004$. Indeed $\delta\ge1$ gives this directly, while $\delta\le1$ implies $D_0/L\ge a/(2+1/b)-2$ and hence $L/D_0<1.001$. Using the upper endpoint of each row in the last display of §4, we have $(G-a)/7.004>M_*a$ throughout. For $a\ge100$ the denominator is at most $3.2$: for $\delta\ge5$ this follows immediately, otherwise $L/D_0<.1$ and $\delta>1/2$. Again $(G-a)/3.2>M_*a$ in both rows. Thus only $a=5$ needs closer inequalities.

For $a=5,\ t=2$, first take $\beta\le.30$. Then (13) gives $m<50$, whereas (15) and $H>364\delta-5/3$ give
$$
             m>(364-5/3)/7.001>51
$$
since $\delta\ge1$. For $\beta>.30$, $L/D_0<3.334$ by (1), so $m>(364-5/3)/5.334>67.9$ while (13) gives $m<7+30/.4999<67.1$.

Finally let $a=5,\ t=1$, so $1/3<\delta\le1$. Here
$$
 L/D_0=\frac{1+\delta+\theta/b}{5-2(1+\delta+\theta/b)}
       <\frac{1+\delta}{3-2\delta}+.001 .
$$
We have
$$
 \frac{\delta(3-2\delta)}{(1+\delta)(4-2\delta)}\ge .175
$$
by checking the endpoints after clearing denominators (the difference is concave). Thus $\delta/(1+\delta+L/D_0)>.174$. Formula (16) gives $m>(364-5)\cdot.174>62$, contrary to (14).

There is therefore no generic defect under (1). The full critical minor of the literal tangent map is a nonzero integer polynomial of total degree at most $2abc$; repeated univariate interpolation yields a nonzero evaluation on $\{0,\ldots,2abc\}$. This proves the required bounded witness in the stated range. We have not used finite rank scans to claim an unbounded conclusion, and the smaller residual widths are not settled here.
