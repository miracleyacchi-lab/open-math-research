# The outer third-axis region at linear middle width

**M, with exact scalar replay C.** In strict rectangular H3 let $L=a+b-2,\ D=c-L,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ Q=E/L$. The literal tangent space at the critical number of points has full span, and the H3 grid witness exists, whenever
$$
 D\ge b/3,\qquad b\ge b_0(a):=
 \begin{cases}
 1000a&7\le a<25,\\
 400a&25\le a<100,\\
 100a&a\ge100 .
 \end{cases}                                                   \tag{1}
$$
The script checks a finite list of **interval inequalities** for the proof, not ranks on sampled formats. Each interval in the argument below covers the entire indicated half-line of widths. No lower bound on the support rank or assumption on the budget slack is made.

Inputs: MIXED_GROWTH in this package; and in Friedland/Workstreams/RECT-H3 at 770ee67351d44ac9d36489d8f7579c205863e9e1, the 2026-12-16 directories five-rows-and-third-width/{TORUS,TORUS_HIGH}.md, linear-outer-width/LINEAR_OUTER.md §§1–3, fixed-axis-and-finite-exception-reduction/{LINEAR_NODAL,ASYMMETRIC_NODAL,OLD_CODE_GROWTH}.md, exact-contact-flags-and-additive-band/EXACT_CONTACT_FLAG.md §3, half-billion-and-middle-strips/FOLDED_CROSSES.md, and the first-axis, second-width and quadratic-width closures in small-axis-and-width-free-reductions, full-second-width-and-small-axis-closure and five-rows-and-third-width, respectively. We use 2026-12-15/linear-50-and-global-negative-packets/WIDE_FREE.md at its own gate, together with the canonical equality and nonnegative-budget theorems. All conormal and growth tests are in characteristic zero.

## 1. The part that does not require a nodal test

Suppose there is a generic defect. We may assume $a<1000,\ E>2b$ by the cited closures. For $Q\ge60$ the canonical index $s\ge\lfloor Q\rfloor$ satisfies $sL<E<(s+1)(L-s)$ after equality and nonnegative budgets. Hence WIDE_FREE gives
$$
                 L>(s-22)s(s-1)>(Q-23)(Q-2)^2.                  \tag{2}
$$

First let $a\ge40,\ Q\le a/4$. For $40\le a<100$ we already have $b\ge a^2$, so apply FOLDED_CROSSES. For $a\ge100$, $b\ge100a$, we apply the finite criterion in §§2–4 of that paper. Put $Y=E/b,\ h=\lceil Y\rceil,\ U=L/D,\ W_0=a+k-3$ where $k$ will be chosen below. As $L/b\le1.01$,
$$
 1.98<Q,\quad Q\le Y\le1.01Q,\quad
 U=\frac{Y+\theta/b}{a-2Y-2\theta/b}<.512,\qquad c>2.95b,
 \quad E+\theta=\frac{abL}{L+c},\quad0\le\theta<1.
$$
Here $(Y+\theta/b)/a\le.252501$. The required slot count follows if
$$
 (a-k)\left(1-\frac{k(h+1)+h}{b}\right)\ge h(k-1-Y)
$$
and $b\ge k(h+1),\ h+1\le k\le a$. We must also have $b>2k-2,\ c>W_0,\ k>\max(C_s,C_b)$ in their notation.

For $Q\le7$ take $k=9$. We have $h\le8,\ U<.083$, so the slot comparison follows from $91(1-89/10000)>48$. By convexity at $Q=1.98,7$,
$C_0=Q+(1+U)Q/(Q-1)<8.264$; the additional $C_1$ only enters for $2<Q<2+U$, where $C_1<4.4$. Also $W_0\le1.06a$ and
$$
 C_b<1.001\left(8.264+\frac{6(1.06)}{295-1.06}\right)<9 .
$$

For $Q\ge7$ take $k=h+2$, so $h\le.2625a,\ k\le.2825a$. The overhead $(h^2+4h+2)/b$ is less than $.18$: for $Q<60$, use $h\le61,\ h/a\le.2625,\ b\ge100a$; for $Q\ge60$, (2) gives $b>(Q-23)(Q-2)^2-1000>30Q^2$ and $h\le1.01Q+1$. Thus the slots fit since $.82(a-k)>2h>h(k-1-Y)$. We have
$$
 C_s=C_0\le Q+1.764,\qquad W_0\le1.253a,\qquad
 \frac{(Q-1)W_0}{c-W_0}\le .427\,Qa/b .
$$
Indeed $1.512\cdot7/6=1.764$. In $C_b$ the extra cost from the prefactor $(b-k+1)/(b-2k+2)$ is at most $.42\,Qa/b$: use $k-1\le1.01Q+2\le1.296Q\le.324a$, $b-2k+2\ge.9935b$, and $Q+1.764+.427Qa/b\le1.257Q$. Hence $C_b\le Q+1.764+.847Qa/b<h+2$ by $h-Q\ge Q(a-2)/b$. The remaining size tests are immediate. This finishes every such low ratio.

If $a\ge240$ and $Q>a/4$, (2) implies $b>a^2$ by substitution at $a=240$ and monotonicity of $(a/4-23)(a/4-2)^2/a^2$. Invoke TORUS_HIGH. We are left with
$$
 7\le a\le39,\quad Y>2,\qquad\text{or}\qquad
 40\le a\le239,\quad Q>a/4.                                   \tag{3}
$$

## 2. Intervals and the genuine contact bound

Use $Y\in(l,h]$ with successive half-integer endpoints starting at $l=2$ in the first range of (3), and successive integer endpoints starting at $l=\lfloor a/4\rfloor$ in the second. Here $h$ no longer denotes a ceiling. Since $D\ge b/3$, writing $A=1+(a-2)/b_0$, we have
$$
 Y\le\frac{a A}{2 A+1/3}<a/2,
 \qquad \beta_-\le\beta=c/b-1\le\beta_+ ,
$$
$$
 \beta_-=\max(1/3,a/(h+1/b_0)-2),\qquad
 \beta_+=aA/l-2 ,
$$
and in the second range we may replace $\beta_+$ by $\min(\beta_+,2)$ since $Q>a/4$ implies $c<3b-a+2$. The assertions follow from $c/b=(L/b)(a/(Y+\theta/b)-1)$. The replay discards only intervals with impossible lower endpoint or disjoint bounds on $\beta$.

Write $m,H,w$ for the actual contacts of TORUS §1.1; in particular $m>0,\ w\le L$, and $m\le L-z$ for the generic first-mark slice rank $z$. We will prove an integer bound $m\le W$ on each interval. The replay checks $1\le W\le b_0+1-\lceil h b_0/(b_0-1)\rceil$, so $m\le b+1-\lceil E/(b-1)\rceil$ for every $b\ge b_0$. By EXACT_CONTACT_FLAG,
$$
 H\le(Q+L/D)m\le Zm,\qquad Z=h+3A .                            \tag{4}
$$
This uses either type of support, with $c-w>1$. The parameter $Z$ in (4) is a scalar, not an annihilator.

### 2.1. A single asymmetric group, $7\le a\le39$

We apply exactly the finite construction of LINEAR_OUTER §§1–3, not its numerical width assumption. Put
$$
 s=\lfloor r/b\rfloor=a-\lceil h\rceil,\quad t=a-1-s=\lfloor l\rfloor\ge2,
 \quad F=r/b-s,\quad N_1=a+s-1,\quad
 C_0=(a-2)(a-l)+N_1,\quad C=C_0/b_0 .
$$
Thus $1-F=Y-t>l-t$. Let $k$ be the normal polynomial rank and put $\lambda=(b-k)/b,\ K=k/b,\ y=(s-1)\lambda$. For $s+1$ nodes, let $\ell$ be the common product corank divided by $k$, $\tau$ the proportion of left degrees $d_i\ge a-1$, and $d_0$ the mean of $\min(d_i-s,t)$. The finite inequalities including the maximal-minor sample loss in LINEAR_OUTER are
$$
 \ell+\tau\le1,\quad d_0\ge t\tau,\quad d_0\ge1-(1-F)/K,\quad
 k-z\le N_1 k/r,\qquad
 \Psi=y(1-\ell-\tau)+\beta(\ell+d_0-F)+K\ell^2<C_0/b .
$$
An additional codimension cost $P$ contributes $P/(kb)$ to the left side.

If $y\le\beta$, then
$$
 \Psi\ge\lambda\min(s-1-\beta,(s-1)(1-1/t)).
$$
Indeed $\Psi\ge y(1-d_0/t)+\beta(d_0-F)$. For $0\le d_0\le1$ use $d_0-F\ge-\lambda(1-d_0)$ and compare the endpoints; for $d_0\ge1$ use $F\le1$ and $\beta\ge y$. The denominator below is checked positive, giving
$$
 W=a-3+\left\lceil\frac{C_0}{\min(s-1-\beta_+,(s-1)(1-1/t))}\right\rceil
                  +\left\lfloor\frac{N_1}{a-h}\right\rfloor .    \tag{5}
$$

For exclusion of $y>\beta$, use the exact rearrangement
$$
 \Psi=(y-\beta)(1-\ell-\tau)+\beta(1-F+d_0-\tau)+K\ell^2 .
$$
Write $X=C/\beta_-<1/2$. Thus $1-F<X$, excluding this case already if $l-t\ge X$. Further $K<X$: if $d_0\le1$, $1-F+d_0-\tau\ge K(1-d_0)+(1-1/t)d_0$, and if $d_0\ge1$ this expression is at least $1-1/t$. Define
$$
 G=(s-1)(1-X)-\beta_+,\quad
 \delta=C/G+X/(t-1),\quad \chi=1-2(s+1)\delta,\quad f=C/(a-h).
$$
The tests on these remaining intervals are
$$
 G>0,\quad X+a^2/b_0<1/2,\quad 0<\delta<1,\quad \chi>f,\quad
 \lfloor f C_0/(1-\delta)^2\rfloor+1\le s ,
$$
$$
                   (1-(1+f)X)(\chi-f)-f/b_0>C .               \tag{6}
$$
We give the details connecting the tests to LINEAR_OUTER §3. We have $1-\ell<\delta$ by bounding $1-\ell-\tau$ and $\tau$ separately, and $k<C_0/(1-\delta)^2$ by $K\ell^2<C_0/b$. In the saturated factors $M(T)=U(T)V(T)$, the constant row combinations of $V$ killing all nodes have dimension at least $k(1-(s+1)\delta)$. Dividing by the node polynomial gives independent rows in the degree-$(t-1)$ sample interpolation space. Its dimension is $tc-r$ and $(tc-r)/c\le1-F+a^2/b<1/2$, as $r/b+r/c\ge a(b+c)/(L+c)$. The two-point disjoint-image result of ASYMMETRIC_NODAL §3 therefore shows that the combinations evaluated at each fresh parameter modulo the row space of $V$ at each sample have dimension at least $\chi k$.

Now take $q'=\lfloor fk\rfloor+1\le s$ fresh parameters. Failure of minimum rank $q'$ for a nonzero combination of the restricted first-arm matrices at any sample costs at least
$$
 (b-k-q'+1)(\chi k-q'+1)-(q'-1)
 \ \ge\ bk[(1-(1+f)X)(\chi-f)-f/b_0] .
$$
Indeed with $V$ and the value of $U$ at that sample fixed, the degree-$s$ increments of $U$ with rows in the node-killing combination space preserve node products and can vary independently at the $q'$ parameters. A fixed active combination therefore gives the determinantal cost on the indicated restricted row space. The projective combination subtracts at most $q'-1$. As in LINEAR_OUTER §3 this is in the ambient factor chart before sample constraints, preserves the gauge subtraction, and the sample bound still holds. By (6) the loss contradicts $\Psi<C_0/b\le C$. Otherwise the true first-arm equations cost $q'$ per sample by the bilinear incidence of that section, also impossible since $q'r/(kb)>f(a-h)=C$. This proves (5) in all cases.

### 2.2. Five simultaneous groups, $40\le a\le239$

Set
$$
 V=\lfloor\max(a/4,l/A)\rfloor+1,\quad g=V-5,\quad N_1=a+g-1,\quad
 C_0=(a-2)(a-l)+N_1 .
$$
Here $V$ is a number of nodes, $10\le V\le\lfloor r/c\rfloor+1$, since $r/c\ge Q$. Divide them as evenly as possible among five groups, writing $s_i+1$ for the respective sizes, so $s_i\ge1,\ \sum_i s_i=g$. Use the degree-$N_1$ polynomial space with equal values within each group, of dimension $a$. The proof of TORUS_HIGH §1 applies without changing the count: all factor degrees or allowances are at least $\lfloor r/c\rfloor$, so evaluations at these $V$ nodes are independent in the factor space before the sample constraints. For normal rank $k$, $u=b-k$ and mean left degree $\bar d$, (2) there gives
$$
 (g-1)u+\sum_{i=1}^{5}\min(0,\beta b-(s_i-1)u)
                  < C_0+\beta b(r/b-\bar d) .                \tag{7}
$$
Indeed each group contribution is its corank proportion times the quantity in the minimum plus a nonnegative correction. We also have $k-z\le N_1k/r$.

A useful sharpening is $r/b-\bar d\le u/b$. Put $s=\lfloor r/b\rfloor,\ F=r/b-s$. All degrees are at least $s$ and at most $(1-F)b$ columns can have degree $s$ by sample interpolation. Thus $r/b-\bar d\le\min(F,(1-F)u/k)\le u/b$.

The replay checks $g-1>\beta_+$ and
$$
 u_0=\left\lceil C_0/(g-1-\beta_+)\right\rceil\in[1,b_0],
 \qquad (\lceil V/5\rceil-2)u_0\le\beta_- b_0,\quad
 (4-\beta_+)b_0\ge C_0 .
$$
Subtract $\beta u$ from the left of (7). This gives a concave function of $u$ which must be $<C_0$. At $u_0$ every minimum is zero and the value is at least $C_0$. At $u=b$ it is at least $(g-1-\beta-\sum_i(s_i-1))b=(4-\beta)b\ge C_0$. Thus $u<u_0$, so one may take
$$
                   W=a-3+u_0+\lfloor N_1/(a-h)\rfloor .         \tag{8}
$$

## 3. Excluding the remaining contact ranks

Below $\pi_0=1-n(n-1)/(2b_0)$ is a lower bound on the probability of distinct columns by a union bound. Put $q_0=\lfloor l\rfloor,\ H_0=ZW$ with $Z$ as in (4). The column dimensions before moving cuts are between $q_0$ and $\lceil h\rceil$ inclusive. The latter bound, valid even at an integral endpoint $Y=h$, replaces $q+1$ in MIXED_GROWTH (M): only the actual bound $q_j$ on each cut dimension cost was used. Likewise the ordered-pivot variant may use just $q_0$ forms at each position.

For (5) use the long selection of MIXED_GROWTH §4 with
$$
  \rho=\lfloor b_0/2-H_0\rfloor>0,\qquad N_0=(a-h)b_0-b_0/2 .
$$
Then $H+\rho\le\lfloor b/2\rfloor$ and $N=r-H-\rho\ge (a-h)b-b_0/2\ge\max(b,2\rho)$; the last comparison holds at $b_0$ by replay and then by $a-h>1$. With $B$ the ordered-pivot sum at $q_0$, the replay finds $n\in[1,32]$ and $\epsilon\in\{1/5,2/5,1/10\}$ for which, putting $T=\min(B,(1-\epsilon)N_0)$,
$$
 \pi_0>0,\qquad
 d=(\pi_0 T/\rho)^{1/n},\qquad
 d\left(1-\frac{na}{N_0-T}\right)>
                 A(1+H_0/\rho)+H_0/b_0 .                      \tag{9}
$$
This contradicts (A), since for $d'<d$ the strict size condition holds and $N-(d')^n\rho/\pi\ge N_0-T$. Let $d'\uparrow d$.

For (8) choose $\rho=\lceil(a-Z)m\rceil$, so $H+\rho\le am$ by integrality. The replay verifies $Z<a,\ W\le b_0-a$ and
$$
 \rho\le\rho_0=\lceil(a-Z)W\rceil,\qquad
 N=r-a\ge N_0=(a-h)b_0-a\ge2\rho_0 .
$$
Therefore the genuine short selection of TORUS §1.1 applies, with $P_*=(H+\rho)w$ and $P_*/(b\rho)\le Aa/(a-Z)$.

Take **four** product-form blocks, unrelated to the five nodal groups. For $i=0,1,2,3$ set
$$
  t_i=\min(q_0,\lfloor(a+3-i)/4\rfloor),\qquad
  n_i=\lfloor(n+3-i)/4\rfloor .
$$
Their dimensions sum to at most $a$ and their multiplicities sum to $n$. Put
$$
 z_0=1-\frac{H_0}{b_0}\sum_i\frac{n_i}{t_i},\quad
 T=z_0\min\left(\prod_i\binom{t_i+n_i-1}{n_i},N_0\right),\quad
 A_0=n(a+\lceil h\rceil H_0/b_0).
$$
For each interval the replay finds $4\le n\le8$ with
$$
 z_0>0,\qquad
 d=\left(\frac{9\pi_0 T}{10\rho_0}\right)^{1/n},\qquad
 d\left(1-\frac{10 A_0}{T}\right)>\frac{Aa}{a-Z}.              \tag{10}
$$
Here $\gamma\min(B_*,N)-d^n\rho\ge\pi T/10>0$, $A_*\le A_0$ in the notation of MIXED_GROWTH with the actual column upper bound. Thus (10) contradicts (M).

Both comparisons are tested by positive rational powers after rearranging, with no approximate roots. The accompanying replay verifies (5)–(10) and their gates on 537 half-unit and 5,172 unit intervals. All branches of (3) are thereby excluded. This proves (1); a nonzero full minor of the literal tangent map has integer coefficients and degree at most $2abc$, so repeated univariate interpolation supplies the required integer-grid witness on $\{0,\dots,2abc\}$.

**O.** No claim about smaller widths or the strip $0<D<b/3$ follows from this proof alone.
