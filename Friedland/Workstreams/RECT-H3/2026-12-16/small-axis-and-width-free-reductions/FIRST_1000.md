# Whole-plane Hessian incidence and the 1,000 first-axis bound

**M.** In the strict rectangular H3 range, every $a\ge1000$ has actual full critical tangent rank and the required bounded integer witness. No further width, third-axis, ratio, parity, support or slack gate is imposed. This does not assert the unrestricted theorem below that threshold.

All input paths lie under Friedland/Workstreams/RECT-H3 at c4d230998d81df0fa3472ba8ca5e3970793d72d1. Write **F10** for 2026-12-16/inclusive-boundary-and-narrower-box/EFFECTIVE_FIRST_10000.md. We use its notation and finite constructions (including the references in its introduction), not its numerical threshold. Additional references under 2026-12-15 are all-c-coverage-and-mixed-hessian/MIXED_HESSIAN.md, linear-50-and-global-negative-packets/LINEAR_50.md, bounded-gale-closure-and-extended-negative-routing/FRACTIONAL_PURE_ARM.md, non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md and normal-eight-nine-and-coupled-cauchy-modules/AXIS_SUM.md.

## 1. Setup and genuine tests

Suppose a generic defect. Use
$$
  A=a-1,\quad B=b-1,\quad L=A+B,\quad N=ab,\quad r=R,\quad
  X=b/a,\quad D=c-L,\quad Q=E/L,\quad d=E-L .
$$
The archived short, diagonal and small-deficit theorems imply $D\ge1$, $d\ge10$; AXIS_SUM gives $d>\sqrt b$. We have $1<Q<a/2$, $r>N/2$. By LINEAR_50 and the exact floor, and by the equality, nonnegative-budget and WIDE_FREE results as in F10 §1,
$$
 Q+1/L> a/(52X),\qquad
 L>(Q-23)(Q-2)^2\quad\text{if }Q\ge60 .                       \tag{1}
$$
In particular for $Q>.06a$,
$$
 X>\frac{(Q-23)(Q-2)^2}{a}-1>123 .
$$
For $Q>.15a,.30a,.47a$ respectively, the same bound gives $X>2780,24590,97900$. To check each substitute the respective lower bound for $Q$ and $a=1000$; the expression increases with $a$ at each such ratio. Thus $X\le6$ implies $3.1<Q\le.06a$.

Write $S=\sum_i J_i,\ H=\dim S,\ m=\dim J_i>0,\ Z=S^\perp,\ p_Z=E-H,\ g=\dim(Z\cap K_i)=p_Z-w$, with $m+w+j=L,\ w>0,\ j\ge0$. Let $M=\dim(S\cap U_i)$ for the pure second arm $U_i$, $z=B-M$. In either support case, $M\ge m-A$, $z\le w$ and F10 (4) gives
$$
 H\le(1+\eta)Qm,\qquad p_Z\ge(1-\eta)Qw,\qquad
 \eta=\frac{\xi}{1-2\xi},\quad \xi=(E+1)/N                       \tag{2}
$$
when $\xi<1/2$. Whenever $m\le B-\lceil E/B\rceil+2$, the exact flag also gives
$$
 H\le(1+L/(QD))Qm,\qquad p_Z\ge(1-m/(QD))Qw .                  \tag{3}
$$
Here $c-w\ge D+1>1$ ensures the full-support refinement. All incidence tests are on generic actual contacts; only the specified auxiliary tests use specialized models.

We recall an important consequence of the genuine plane selection in F10 §§3,5. If an integer $e_0$ satisfies
$$
 H+e_0\le a(m+j),\quad
 \lceil(H+e_0)/a\rceil\le b-a,\quad e_0g>Hw,                    \tag{4}
$$
then on $r-a$ generic old pairs there are full-spark scalar coefficient vectors $\alpha_i\in\mathbb C^{e_0}$ and a nonzero map $F:\mathbb C^{e_0}\to Z$ with each $F(\alpha_i)$ separately singular at its own pair. Indeed retain a projected basis of the selected directions and $e_0$ extra. Take the entire space of scalar relations, with the selected lifts independent modulo selected radials. Its outside coefficient functionals are full spark by permutation symmetry as in GOLDEN_RATIO §1. Before applying the moving-radial correction the map $F$ is restricted at the retained directions by at most $(H+e_0)w<e_0p_Z$ conditions. The correction gives the stated old singularities. Such an $F$ also kills every radial pair in every component, so **it annihilates the full differential in DUAL_SUBMERSION at the old pairs and coefficients**. We will use this for $X>6$ when useful; for $X$ near $1$ the next variation is needed.

**Selected-count variation.** Replace the selected count $a$ by $t\le a$ in the first two conditions of (4), replacing $b-a$ by $b-t$. The same conclusion holds on $r-t$ old pairs. Indeed the $t$ selected first and second lists are independent. At each selected label the generic chosen second projection, of dimension at most $b-t$, is disjoint modulo the own mark from the other $t-1$ selected second marks. As in F10, first use permutation symmetry fixing this label for the rank of other marks modulo the entire second projected space; then take a general subspace of the indicated size. Projection of a relation modulo the selected second span now forces every projective second velocity to vanish, after which independence of the second list forces every first velocity to vanish. This proves precisely the required independence. Outside permutations remain available throughout. No arbitrary independence of the contact planes is being used.

## 2. Whole-plane Hessian test

Let $n_i$ for $i=1,2$ denote the two projective projection ranks of the $m$-plane $J$ at one mark (not label indices in this paragraph). Put
$$
          \ell=n_1+n_2-m,\qquad T=n_1n_2-\binom{\ell}{2}.
$$
Then, whenever the DUAL_SUBMERSION condition (3) there holds at sizes $A,B$ on $r-1$ old pairs with $1\le e\le r-1$ and $e\le T-H+m+j$, one necessarily has
$$
                             e g\le m(L-m).                   \tag{5}
$$
In contrast to a rectangle of velocities, this test retains all the mixed symmetric products of one plane.

Indeed split $J$ as its two pure kernels and a complement of dimension $\ell$ mapping injectively to both factors modulo the pure projections. In those bases the products $v_1\otimes u_2+u_1\otimes v_2$ fill all three rectangles involving a pure projection and the symmetric square of the complementary block. Their exact dimension is $T$. By MIXED_HESSIAN Step 1 every element of $Z\cap K_i$ annihilates this product space also at full support. In the pair quotient $A\times B$, let $l$ be the dimension of the intersection of the product space with the span of the $r-1$ other generic radials. Since $AB-(r-1)=d$,
$$
                d-T+l\ge g=d-H+m+j,\qquad l\ge T-H+m+j .
$$
A general $e$-plane of the corresponding old coefficients has every $e$ columns independent by permutation symmetry as in MIXED_HESSIAN Step 3. Impose its sums modulo the product space. Submersion in the old variables and coefficients gives $e(AB-T)$ independent constraints, with the $m$-plane held fixed. Formally one may stratify its Grassmannian by projection ranks and work on charts for the product space of constant dimension $T$; the submersion does not require a derivative in that Grassmannian. The plane costs at most $m(L-m)$ and the coefficient plane $e(r-1-e)$. The incidence dominates the old pairs with fiber dimension at least $e(l-e)$ by varying the last plane alone. Therefore $e(d-T+l)\le m(L-m)$, proving (5).

If both $n_i\ge\lambda m$ with $0\le\lambda\le1/2$, then
$$
                            T\ge\lambda(1-\lambda)m^2 .        \tag{6}
$$
For fixed $n_1$, decreasing $n_2$ by one while $n_1+n_2>m$ decreases $T$ by $n_1-\ell+1>0$, and likewise after exchange. Reduce to sum $m$ and use the product minimum at the endpoints (or use the continuous lower bound $n_1n_2-\ell^2/2$, nondecreasing in both coordinates on this region).

## 3. All $X\le6$

Here $3.1<Q\le.06a$. In this section the auxiliary submersion holds both at $A,B$ on $r-1$ marks and at $a,b$ on $r-t$ marks, $t\le a$, up to $e\le.60a$. Indeed the old count $R_0$ satisfies $R_0\ge .879N$ and the minimum-rank number $K_0$ of DUAL_SUBMERSION exceeds $.65a$ since $.65(1+.35/X)\le.8775$. Thus
$$
 2K_0(R_0-e+1)>1.30a(R_0-.0006N)>.60a(N+R_0).
$$
For $Q<16$ even $.70a$ is allowed: $R_0>.966N$, $K_0>.8a$. Also, directly from $(c-w)H\le cQm$, $w\le L-m$ and $L/D<\eta$,
$$
 g\ge (Q-1)(L-m)\left(1-\frac{Q}{Q-1}\eta\right).             \tag{7}
$$
By FRACTIONAL_PURE_ARM in both orientations, as in LINEAR_50 (1), whenever $H\le C Qm$,
$$
        n_1/m\ge1-\frac{C}{1-2/a}\frac B L,\qquad
        n_2/m\ge1-\frac{C}{1-2/a}\frac A L .                   \tag{8}
$$

First take $Q\ge16$. Here $\eta<.159$ and for $X>2$ even $\eta<.111$. Thus $g>.83(Q-1)(L-m)$ by (7). Take $e=\lfloor .58a\rfloor$. Since $.579\cdot.83\cdot15>7$ and $m<L\le7a$, (5) is impossible, so $T-H+m+j<e$.

* If $X\le2$, then $B/L\le .667$. By (8) with $C=1.159$, both projections exceed $.22m$, so $T>.17m^2$. Hence $m<.42a$: otherwise $T-H+m\ge (.17m-1.159Q+1)m>.58a$.
* If $2<X\le6$, $B/L<.858$. Using $C=1.111$ with the more precise $B/L\le(6a-1)/(7a-2)<.85725$, both projections exceed $.045m$. Hence $T>.042m^2$ and $m<1.6a$, since $.042(1.6)>1.111(.06)$.

Both cases now have $m\le B-\lceil E/B\rceil+2$ (use $E/B<.121a$), so (3) replaces $C$ by $1.003$: indeed
$$
 L/(QD)<\eta/Q=\frac{L/N+1/(QN)}{1-2\xi}<.003 .
$$
Applying (8) **again** gives both projections greater than $.137m$, so $T>.117m^2$. Hence $m<.52a$ since $(.117\cdot.52a-1.003\cdot.06a+1)(.52a)>.58a$. Now $m/D\le(.52a/L).159<.042$. Set $e_0=\lceil1.13m\rceil$. By (3) we have
$e_0g>Hw$ since $1.13(1-.042-1/16)>1.003$. Moreover $e_0<.60a$.

For $3.1<Q<16$ we have $\eta<.035$, $g>.94(Q-1)(L-m)$ and $n_1>.11m$, $n_2>.48m$ by (7)–(8). If $m\ge .42a$, use the mixed-rectangle test (M) with the gates of LINEAR_50:
$$
       x=\lceil .10m\rceil,\qquad y=\lceil 11Q\rceil,
       \qquad e=\lfloor .48a\rfloor .
$$
Then $x\le n_1$, $y\le n_2$, $x+y\le .10m+178\le m$, and $xy-H+m+j\ge(1+.065Q)m>.48a$. But (M) would give $.479\cdot .94\cdot 2.1a<x+y\le.70a+178$, impossible. Thus $m<.42a$. Take $e_0=\lceil1.65m\rceil<.70a$. Then $e_0g>Hw$ by (2) since $1.65(.965-1/3.1)>1.035$.

To apply the selected-count variation in both cases set $t=\lceil (H+e_0)/m\rceil$. We have $H/m\le1.159(.06a)$, $e_0/m\le2.65$, hence $t\le .074a$ for $a\ge1000$. Each local size is at most $m<.52a<b-t$. The asserted full-spark old tuple contradicts the proved auxiliary submersion. This completes $X\le6$.

## 4. Contact bounds at $X>6$

If $1<Q<1.5$, then $X>12.8$ by (1), $E<c$, $\alpha=1-L/c>.998$ and $d/a>.113$ since $d>\sqrt b$ and $X>a/(52\cdot1.501)$. Use F10 (5) and its actual Kronecker batches ($b<E<2b$). With $y=Q-1$ their number of tests $k$ satisfies
$$
 ky\ge ((a-6)/4)(B/L)d/(A+d)>23.3,\quad
 ky(M/m)\alpha\le(1+y/\alpha)(1+y\alpha)<2.26 .
$$
Consequently $m<1.11a$.

If $1.5\le Q<15$, use the following rows. Here $\eta_*$ bounds $\eta$ in (2), and $k$ is the number of genuine generic tests in GRAPH_QUOTIENTS.
$$
\begin{array}{c|c|c|c|c}
 Q& X>&\eta_*& k & m/a<\\ \hline
 [1.5,2)&9.6&.0023&330&1.02\\
 [2,4)&6&.005&199&1.031\\
 [4,15)&6&.019&54&1.45
\end{array}                                                    \tag{9}
$$
Indeed $(k+1)\lceil E/b\rceil\le a$ by bounding the ceiling by $3,5,18$ respectively. The bounds on $m$ follow from $M\ge m-A$ and
$$
     M/m\le (1+\eta_*)Q/[k(1-1/((1-\eta_*)Q))],
$$
using convexity to check both endpoints. For $X>9.6$ use (1).

For the next intervals use the variable paired-block construction in F10 §2.2 with **one fewer base block reserved at the end**. Specifically $q=\lfloor E/B\rfloor=2n+h$ with $h\in\{1,2\}$, so the last block is of size in $[B,3B)$. Its sixteen arbitrary tests cost at most $51$ rows by GRAPH_QUOTIENTS (if the block has dimension $B$, use the same rank-$B$ image and independent test radials). Its codimension is at most $2z$ when $M>B/2$, exactly as in F10 by $16M(p_*-z)\le3B p_*$. Each pair realizes $k$ generic tests on $k$ rows as there; thus the row cost is $\le kQL/(2B)+51$. Use the following constants:
$$
 \begin{array}{c|r|r|r|r|r}
 Q& x=B/a\ge x_0& k & C & \beta & u_0\\ \hline
 [15,30)        &5.999&50&1.038&.80&.35\\
 [30,.06a]      &5.999&25&1.082&.90&.35\\
 (.06a,.15a]    &123&12&1.22&.95&1\\
 (.15a,.30a]    &2780&6&1.006&.98&2.3
 \end{array}                                                    \tag{10}
$$
In the last two lines, (1) actually gives $X>123.46,2780.80$ respectively. Each row cost is $\le a$, using $L/B\le1+1/x_0$. Here $H\le C Qm$ and $p_Z\ge (2-C)Qw$. For the first three rows this follows from (2). In the fourth $D/L>1.32$ by the exact floor. In addition to (3), if $m>B-\lceil E/B\rceil+2$ use the general flag of EXACT_CONTACT_FLAG and ADDITIVE_BAND:
$$
 H\le Qm(1+L/(QD)+Ln_1/(mD)),\qquad
 p_Z\ge Qw(1-(n_1+m/Q)/D).
$$
Here $m>b-a$, $n_1\le a$, $X>2780$, $Q>150$, giving the asserted constants.

The case $M>B/2$ contradicts (7) of F10, since
$(1+4/k)(1+1/x_0)/2+2/Q<2-C$ in each row. Assume $M\le B/2$. Then $2n>QL/B-3\ge Q(\beta+.999/x)$. Put $u=M/a$. If $u\ge u_0$, (6) of F10 gives
$$
 (\beta+.999/x)\left(u+\frac{(k-4)u(x-u)}{2((k-4)u+2x)}\right)
               \le C(1+u).                                     \tag{11}
$$
In each row this fails throughout $u_0\le u\le x/2$. Here are details so the check needs no dimension search. The left minus right is concave in $u$. At $u=x/2$ it is
$(\beta x+.999)(1.5-2/k)/2-C(1+x/2)$,
an increasing affine function positive at $x_0$. At $u=u_0$ the left is
$$
       (u_0/2)(\beta+.999/x)\frac{kx+(k-4)u_0}{2x+(k-4)u_0}.
$$
Its derivative has the sign of
$[\beta(k-2)v-1.998k]x^2-3.996vx-.999v^2$ with $v=(k-4)u_0$. In each row this quadratic has positive leading coefficient and is positive at $x_0$, hence remains positive. At $x_0$ the left of (11) exceeds the right by more than $.05$ in every row, by substitution. Thus
$$
                         m<(1+u_0)a .                          \tag{12}
$$

## 5. Optimized old incidence, $X>6$ and $Q\le.15a$

We use the old-coefficient proof of F10 §3 with its retained overlap term. The following bounds suffice. Here $T_0$ bounds $e/a$ for the actual old span, $\epsilon_*$ bounds $(N-R_0+a)/N$ with $R_0$ old labels, and $M_*$ is a lower bound for $a^{-2}\sum_{i=1}^a\min(i-1,k')$ at their common coefficient rank $k'$.
$$
 \begin{array}{c|c|c|c|c|c|c}
 Q &e_0& T_0&\epsilon_*&X>& k'/a>&M_*\\ \hline
 (1,1.5)&\text{lines}&3.7&.0021&12.8&.97&.499\\
 [1.5,2)&\lceil3.04m\rceil&3.102&.0027&9.6&.97&.499\\
 [2,4)&\lceil2.13m\rceil&2.198&.0051&6&.97&.499\\
 [4,15)&\lceil1.4m\rceil&2.031&.018&6&.97&.499\\
 [15,.06a]&\lceil1.09m\rceil&1.473&.0704&6&.91&.495\\
 (.06a,.15a]&\lceil1.04m\rceil&2.081&.1513&123&.84&.486
 \end{array}                                                    \tag{13}
$$
Here is a justification of all input choices. In the first row use the long selection of F10 §3 with $u=H-m<dm/(\alpha L)$. If $u=0$, COMMON_TANGENT applies since $r>5L+11$. Otherwise $g=d-u+j>.918d$, so
$t_*=\lfloor(u+1)p/g\rfloor+1\le 2(1.5)m/(.998\cdot.918)+1<3.7a$. Thus $2t_*<b$, $r-t_*\ge b$, $r>3t_*$ and $R_0=r-t_*$. The identical moving-radial argument, using STATIONARY_FOURIER as in F10, gives $e\le t_*$.

In all other rows use (4), $R_0=r-a$. For the three rows from (9) use $g\ge((1-\eta_*)Q-1)w$ to check $e_0g>Hw$. In the last two rows (12) gives $m<1.35a,2a$ respectively, so (3) holds. In the penultimate row $D/L>12$ gives $H\le1.006Qm$, $p_Z\ge.998Qw$; in the last $D/L>4.5$ gives $H\le1.004Qm$, $p_Z\ge.999Qw$. Again $e_0g>Hw$. Throughout, $H+e_0\le a(m+j)$ and $\lceil(H+e_0)/a\rceil\le .31a+5<b-a$ by the displayed estimates. Hence the irreducible old-label construction gives $e\le e_0$ and (13) follows from the bounds on $m$. For the rank column use $(1-h)(1-h/X)>\epsilon_*$ for the indicated $h$; the triangular-tail estimate gives a lower bound $(1-(1-h)^2)/2-1/(2a)$ on the normalized sum, rounded down to $M_*$.

Finally (9) of F10 implies
$$
        (M_*-\epsilon_*(T_0+1))X\le (1+T_0)^2/4 ,
$$
whereas in every row the coefficient is positive and the reverse strict inequality already holds at the tabulated lower endpoint of $X$. The tightest of those six arithmetic margins is $123(.486-.1513\cdot3.081)-3.081^2/4>.067$. This completes $Q\le.15a$.


## 6. High ratios: nodal and outer-code estimates

Here $Q>.15a$. For $Q\le.30a$, §4 gives $m<3.3a$ and $H\le1.006Qm$. For $Q>.30a$ use the saturated two-node incidence proved in F10 §4. In its notation $J\ge Q/2-1$, $N_1<1.5a$, $u=b-k$, $k-z_1<3$, $m<a+u+3$. The full coefficient, gauge and sample calculation there gives both
$$
 (J-1)u<a^2+3a+(c-b),\qquad
 (J-1-(c-b)/k)u<a^2+3a .
$$
Here $X>24590$, $Q>300$ and $c/b<a/Q-1<2.334$. Also $a^2/b<.041$ by $X>(.30a-23)(.30a-2)^2/a-1$ and $a\ge1000$ (the latter lower bound divided by $a$ increases). Thus $u/b<(.041+.001+1.334)/148<.01$. The second coefficient now exceeds $.488Q$ and $m<8a$. If $c<1.1b$, then $Q>.47a$ by (1)'s width and the exact floor, giving $m<6a$.

First suppose $D\ge3L/a$. As in F10 §5, take all scalar relations with the indicated nullity $\rho$ to get an outside full-spark code. The table records $H\le C Qm$, lower bounds for $X$ and $N_0/N=(r-a)/N$, and the chosen comparison rank fraction $\lambda$:
$$
 \begin{array}{c|c|c|c|c|c}
    & C&\rho&X>&N_0/N>&\lambda\\ \hline
 .15a<Q\le.30a&1.006&8m&2780&.699&.135\\
 Q>.30a,\ c\ge1.1b&1.035&8m&24590&.49&.135\\
 c<1.1b&1.71&12m&97900&.49&.15
 \end{array}                                                    \tag{14}
$$
In all rows $m<8a$ so (3) applies. For the second row use $D>.099b$, for the last use $H\le(Q+a/3)m$. We have $H+\rho\le a(m+j)$ and $\lceil(H+\rho)/a\rceil\le 8a+1<b-a$. Thus the normalized tested rank, by GOLDEN_RATIO §1, is at most
$$
                  Cm/\rho+1/Q+Cm/L <\lambda ,
$$
using respectively $m/a<3.3,8,6$.

But for each column of OUTER_CODE the dimension $q'$ is at least $150$ and at least $.149a$. Suppose the column product rank is $<\lambda q'\rho$. In the isotropic limit, counting components with first projection dimension $\ge3q'/4$ exactly as in F10 §5, the number of discarded labels (including owners and the chosen product basis) is at most
$$
            a+\lambda q'\rho+\lambda\rho^2/(1/4-1/150).
$$
With $q'\le a$ and $\rho/a\le26.4,64,72$ this is below $.21N_0$ in the first two rows and $.09N_0$ in the third by direct substitution. The remaining code span has fractional dimension at least $.79,.79,.91$ respectively. The degree-three germ argument is allowed since $h\ge3q'/4>.11a$ implies $\binom{h+3}3\ge72a$. It gives fractional product rank at least $.79(3/16)>.135$ in the first two rows and $.91(3/16)>.15$ in the third. This contradiction in every column and the direct summation argument of F10 exclude this regime.

## 7. Near the diagonal: charging crossing edges by gaps

Now $1\le D<3L/a$, still with $Q>.15a$, so $X>2780$ gives $Q>.498a$ by the floor. Thus $b>.11a^3$ by (1), and $b\ge310(a+D)$ since $310a/b+930L/(ab)<1$. If $D<100$, then $(aD-1)(2a-4+D)<2b$ by $a\ge1000$, so NEAR_DIAGONAL applies.

For $D\ge100$ repeat the actual cycle of F10 §6, keeping $D_0=2m_0-b$ for $m_0=\lfloor r/a\rfloor$. Here
$$
           m_0\ge154(a+D),\qquad 32\le D_0\le D/2 .
$$
The four offsets and their complements used there have at least $a/8$ donors in each class: substitute $n=\lfloor a/5-h/4\rfloor$, $v=\lfloor a/14\rfloor$, $0\le h\le a/2$ in $2n,a-3n-h-v,2v,n+h-v$, using $a\ge1000$. The receiver tests $1\le d_i\le D_0+3$, $d_i+2\le\ell_g\le a+D$ hold unchanged. The equal-mean demand and change estimates of F10 §6 still give $(D_0-6)m_0\le X_g\le(D_0+12)m_0$ because $m_0\ge154(a+D)$ and $\sigma\le5m_0$. Thus before residue rounding the fractional class counts are between $.09m_0$ and $1.45m_0$ by the $a/8$ donor lower bound and $D_0\ge32$. The change by at most $D_0+4$ in the same exact residue argument leaves integral target counts between $.08m_0$ and $1.5m_0$, with unchanged class sums and exact weighted demands.

We prove that the assignment to actual donors remains possible. Fix one class of $n'\ge a/8$ donors and again arrange the target intervals consecutively on the circle of circumference equal to the class sum. The provisional starts are equally spaced as in F10. Require distance $>1.55m_0$ to each of the two forbidden target intervals. At most $12$ positions are forbidden per donor by spacing $\ge m_0-1$; at most $82$ donors are forbidden per position by counting intervals of length $\ge.08m_0$ intersecting an arc of length $3.1m_0$, each excluding at most two donors. Since $12+82<n'$, Hall applies (sets up to $n'-12$ see at least that many positions, larger sets see all). Move to the actual consecutive donor intervals in this order, with starting errors at most $3a$. All edges at circular distance $\le m_0/2$ avoid forbidden targets since $3a+m_0+2+m_0/2<1.55m_0$. Their degrees are at most $28$ per donor and $4$ per target by the interval lengths (for a target the integer degree is at most $2+2.5m_0/(m_0-1)<5$). Put a lower bound $p_0=3(a+D)\le 3m_0/154$ on every allowed edge. Residual margins are nonnegative.

For the Hall slack, consider a nonempty proper set of donors with union $U$ and target neighbors of union $V$. The original slack $S=|V|-|U|$ is at least the sum of $\min(G,m_0)$ over the complementary gaps of lengths $G$ in $U$, hence at least $m_0-1$ per gap. We charge only the **crossing edges**, from outside donors into $V$, rather than the full degree of each nearby donor.

Lift a gap to $(0,G)$ on the real line. For any such edge in the gap take a lift of the target interval meeting the $m_0/2$-neighborhood of its outside donor. This lift also meets the periodic $m_0/2$-neighborhood of $U$, so its start is at most $m_0/2$ or its end is at least $G-m_0/2$. Charge the first possibility to the left, the other to the right. For the $j$-th outside donor from the left, a target charged left must end at or beyond $(j-1)(m_0-1)-m_0/2$. No $j\ge4$ is possible because its start is $\le m_0/2$ and its length $\le1.5m_0$. For $j=1$ these targets meet an interval of length $m_0$ so there are at most $15$; for $j=2$ they meet an interval of length $1$, at most three; for $j=3$ they contain the point $m_0/2$, at most two. The same applies from the right. Thus each gap has at most $40$ crossing edges and its charge $40p_0\le120m_0/154<m_0-1$. This proves all residual Hall inequalities (empty and full donor sets are automatic). Restore the lower bounds after integral flow and apply the genuine cycle realization of SECTOR §§1–3, just as in F10 §6.

The resulting nonzero full minor of the actual tangent map has integer coefficients and total degree at most $2abc$. Repeated interpolation supplies a nonzero value on the official integer grid $\{0,\ldots,2abc\}$.

**O.** The bound here leaves $5\le a<1000$ to be combined with other theorems and further arguments. The proof uses finite rational inequalities, not a finite rank scan or an unstated threshold.
