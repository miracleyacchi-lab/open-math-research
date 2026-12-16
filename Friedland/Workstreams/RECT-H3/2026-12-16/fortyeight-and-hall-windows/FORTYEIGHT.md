# A mixed long selection and the unconditional first-axis cutoff 48

**M+C.** At every strict rectangular H3 format with $a\ge48$, the critical tangent span is full, hence the grid witness exists. This extends BALANCED_HESSIAN, HUNDRED and SIXTYFIVE and uses their frozen inputs. In addition use HALL_WINDOW for $a\ge48,b\ge4a,0<c-L\le b/3$ (its first four gaps are already closed), and at e4a9da0519249347ba7059daf27d2121e06b2634 under Friedland/Workstreams/RECT-H3/2026-12-16 use half-billion-and-middle-strips/FOLDED_CROSSES and fixed-axis-and-finite-exception-reduction/OLD_CODE_GROWTH §1.

The already established reductions leave
$$
48\le a\le64,\quad 1\le X=b/a<400,\quad c>L=a+b-2,\quad
r=\lceil abc/(L+c)\rceil,\quad E=ab-r>3b,\quad Q=E/L.
$$
Here $r>ab/2$; after canonical equality and nonnegative budgets the integer $s=\lfloor Q\rfloor$ has $2s+1\le a$ and $0<Y=E-sL<L-s(s+1)$. Write $W=s(s-1)$, $\kappa=W+Y$, $f(z)=z(L-z+1)$. We prove two new tools and spell out all quantitative changes in the exact rational replay. The proof does not infer generic rank from an integer routing count.

## 1. A width criterion beginning at six

For $s\ge6$ we use
$$
 Y^2+2WY\le M LW,\qquad
 M=\begin{cases}
 3&6\le s\le9,\\
 7&10\le s\le14,\\
 13&s=15,\\
 10&16\le s\le19,\\
 s-9&s\ge20 .
 \end{cases}
$$
We verify the hypotheses actually used in NEGATIVE_BEYOND, SMALL_Y, MULTICAST, FREE_M and WIDE_FREE. Their tangent columns, shared-edge normalizations, exterior-label incidence arguments and common finite intersection of opens are retained.

### 1.1. $Y<W$, $L\le2\kappa$

In NEGATIVE_BEYOND notation $J=L-Y>W>Y$, quotient $q=1$, remainder $R=Y$, $G=J-R\le2W$. Here $R$ is not $r$. At $s\ge20$ use SIXTYFIVE §2: its 14-template proof for $20\le s<30$ still works, since $r-N\le16s+4\le L-4s$, using the second-vector test whenever $a<3s+2$, and $ab/2-2b>\max(4a-6,2b+4)$.

Suppose $6\le s\le19$. Let $m,n$ be the two bin counts, $u=m+n$. Since $u>(J-1)c/L-1>J-2$, $J/u<2$. The weight construction and arbitrary two-piece split of NEGATIVE_BEYOND §2 still apply ($s-1\ge5$). Here every adjusted demand $d_i\le2W$, and the number $z_i$ of free units on that target is at most two. The final tiling by length $T=W-2$ meets at most four templates per bin. For initial tiny bins $G>W$, the excess and available-bin bounds of NEGATIVE_BEYOND §3 give
$$
 Y'=R-3-2(R+1)/W,\qquad
 \frac mn\le\frac{R+2}{G-2},\qquad
 \frac{m(G-W+1)}{nY'}\le\frac{W+1}{2W-2}\frac{R+2}{Y'}
$$
when $R\ge16$. If the last quotient is at most $\theta<1$, at least $(1-\theta)n$ last-list bins remain available and the least-used choice gives at most $1+(u/n)/(1-\theta)$ complementary pieces.

For $6\le s\le7$ one has $W\ge30,\ Y'\ge.74R$, so $\theta=.82$ works and $u/n\le1+32/28$. Thus there are at most 13 complementary pieces. For $R<16$ the bound is ten as in NEGATIVE_BEYOND. Including free units and final tiles, 19 templates suffice.

For $s\ge8$ we have $W\ge56$. When $16\le R\le30$, use $Y'\ge.76R$, $\theta=.77$, $u/n\le1+32/54$; when $R\ge31$ use $Y'\ge.86R$, $\theta=.65$, $u/n\le1+58/54$. In each case there are at most seven complementary pieces. With three or more such pieces the remaining length is below $2T$ so at most three final tiles suffice; otherwise four suffice. If $R<16$, the initial $d_i$ is at most $W+16=T+18$. With $h$ complements, $h+z_i\le9$ if the residual is at least $T$, followed by at most three tiles. Otherwise $h+z_i\le10$ (just before the last complement the residual was at least $T$), followed by at most one tile. Thus **12** ordinary templates suffice in this range. Moreover a target with a private donor receives at most six templates: with no initial tiny bin this follows from direct tiling; with a tiny bin, a private-demand list is at most $W$ since $G>W$, so at most two complements can be received before the residual falls below $T$. If a complement is received, the residual is at most $T$ afterwards and at most two final tiles suffice.

Write $d_*=19$ or $12$ respectively. Greedy bridge placement needs $p-B>2d_*$ in the notation of NEGATIVE_BEYOND. Here $p-B\ge u/2$, and $c/L>24/(s+1)-1$ since $ab/L\ge a/2$ and $E+1\le(s+1)L$. Thus $u>76$ through $s=7$ and $u>48$ afterwards by $J>s(s+1)$. The forbidden-degree sum is at most $10+2d_*+1<c$.

For projected rectangles, $b\ge b_{\min}=\max(a,s(s+1)+3-a)$. When $a\ge3s+2$ verify $(s+1)^2+d_*s^2+9\le(a-s)(b_{\min}-s)$ to use the sum-of-squares test. Otherwise verify $b_{\min}-s\ge\max(d_*s+3,s+1+6s+3)$ using the private improvement above; this is the independent second-vector test. In both cases $r-N\le(d_*+2)s+4$ gives $N>\max(4a-6,2b+4)$, checked at $b_{\min}$ by monotonicity. There is at most one private lift, so no multi-lift relation remains. The proof of genuine normalized rank in HUNDRED §1 now applies.

### 1.2. $Y<W$, $L>2\kappa$

Use $K=L/15+1$. When $Y\ge15$ apply the single-exception construction of MULTICAST; there are $v=\lceil cY/L\rceil>Y$ clusters and the even increments with one optional odd are available by the inequality in its §1. All owner and tiling bounds in §§1–3 hold with this $K$.

For $1\le Y\le14$ take the concentration in SMALL_Y, including inactive singleton owners. We detail a refinement allowing $W=30$. There are $v=\lceil cY/L\rceil$ active clusters with budgets $L,\ldots,L,b_v$, $b_v\in[1,L]$, remainders $d_j$ modulo $\kappa$. Write $P=\sum_j d_j$. A full budget has remainder $<L/3$ as $L>2\kappa$. The last remainder is at most $b_v/3+2\kappa/3$, so
$$
 P<c(Y+1)/3,\qquad v/c<(Y+1)/L .
$$
The number of active owners is at most $(cY-P)/\kappa+v$. Reserve the same parity bridges as in SMALL_Y. Each inactive owner's adjusted list is $W+Y-(Y\bmod2)$.

For even $Y$ use full templates of length $W$ for the shortfall chains; for $Y=1$ use short ones of length $W-2$. For odd $Y\ge3$ either type can be used. Put $\rho=Y,2,Y-1$ respectively. A positive adjusted partial list below the chosen template length is filled from one template and the complement given to a fresh inactive owner. The initial shortfall is at most $d_j$. The next shortfall drops by at least $\rho$, even upon changing template lengths, since the inactive list exceeds every permitted next length by at least $\rho$. A list at least the next template length is left for final tiling. The number of chain templates and fresh owners used is at most $P/\rho+v$.

Set $\ell=\max(2a-2,2\kappa+1)$ and $v_0=(Y+1)/\ell$. The replay checks
$$
 Y/\kappa+2v_0+(1/\rho-1/\kappa)(Y+1)/3+
 \mathbf1_{Y\ {\rm even}}v_0/2<1 .
$$
Thus enough inactive owners exist; for even $Y$ this also leaves at least $B$ untouched inactive owners since the number of bridges $B\le v/2$, and leaves enough full templates. For odd $Y$, $B\ge c(1-Y/\kappa-v_0)/2>4$. For $Y=1$ the replay checks this last fraction exceeds $1/3+v_0$, ensuring enough short templates. The other odd cases need no specified type count.

The remaining positive lists are at least $W-2$. Concatenate and tile as in SMALL_Y; for even $Y$ put untouched inactive owners first and the short templates first. Every template reaches at most two lists. Since each list has length at most $W+14\le2(W-2)$, each cluster touches at most three tiling templates plus at most one prior incoming piece. Thus the same bridge Hall argument works. Cluster size is at most $L/W+1\le K$.

For all these $Y<W$ the following checks are made with $\ell=\max(2a-2,2W+3)$, $b_0=1-(a-2)/\ell\le b/L$, $C_*=\max(1,ab_0/(s+1)-1)<c/L$. Use $K/L\le1/15+1/\ell$, $8K+11<c$, $6s+6\le b$, and
$$
 r-N\le(2L/15+7)s+4,\qquad
 N-2aK>2L,\qquad f(2s)-E>L+K+2.
$$
The first follows from MULTICAST and the remaining gates use $r>ab-(s+1)L$ and $f(2s)-E>sL-4s^2+2s-W$. As in SIXTYFIVE, $s+1+v_i+5\le6s+6\le b$ suffices for each individual rank, with equality allowed for the size of an independent list. No three-owner test is needed.

### 1.3. $Y\ge W$

At $s=15$ first use $M=10$; use $M=13$ only if the former gate fails. In that case $Y>8W$ by $L>Y$. In all other cases use $M$ as displayed. Let $Y_0=8W$ in the second step at 15 and $Y_0=W$ otherwise. Take $K=ML/Y+1$ and use FREE_M with $M$ exceptions per cluster except for its one optional remainder. The gate gives $ML/Y\ge Y/W+2$, so the required residue bound holds. The number of clusters is at least $v/M>Y/M\ge10$. Use the same ordinary list allocation, two-face templates and clean matching as MULTICAST.

Each cluster has at most two short templates intersecting its ordinary lists. A positive demand $P_i$ is at least $W$ and at most $\kappa$. The adjusted length is at most $P_i+1$. Dropping the two boundary templates and allowing total discounts of four gives this bound on ordinary incident labels, also valid with $v_i=0$ for a zero list:
$$
             v_i\le s(2+(P_i+5)/W)\le 3s+(Y+5)/(s-1).
$$
Put $\ell=\max(2a-2,Y_0+s(s+1)+1)$, $b_0=1-(a-2)/\ell$, $C_*=\max(1,ab_0/(s+1)-1)$, $\widehat K=M/Y_0+1/\ell$. Below $m_0$ denotes the actual cluster exception count. The replay checks the following comparisons:
$$
 \begin{gathered}
 (r-N)/L\le\Delta=s(2M/Y_0+1/W)+(6s+M+3)/\ell,\\
 C_*>8\widehat K+2/W+9/\ell,\qquad
 ab_0-(s+1)-\Delta-2a\widehat K>M+1,\qquad
 s-1-(3W+2)/\ell>M+\widehat K,\\
 (b-s-m_0-v_i-5)/L\ge B_0
 :=b_0-(4s+M+5+(5-s(s+1))/(s-1))/\ell-1/(s-1)>0 .
 \end{gathered}
$$
Here the first inequality follows from $r-N\le(2K+Y/W+4)s+m_0+3$. The inequalities guarantee the clean source Hall bound and $N>m_0L+2aK+b,\ N>4a,\ f(2s)-E>m_0L+K+2$, using $f(2s)-E>(s-1)L-3W$ and $K>2$. The last uses $Y<L-s(s+1)$.

**The projected two-owner test.** For $6\le s\le19$ we have $a\ge2s+M$. The image of one owner under all its $m_0$ exceptional restrictions is then the entire compatible space in MULTICAST (2) with the restriction $q_j(B_i)=0$ **removed**. Indeed the original fixed-label space has dimension $N+d_i$, $d_i=\kappa-P_i$, as there. Killing all exceptional rows and columns amounts to projecting out $m_0$ further independent marks in each axis. The first quotient still contains $a-s-m_0\ge s$ dimensions, sufficient for each ordinary group and the at most three special first vectors. All active and special second vectors remain jointly independent by $B_0>0$. Consequently the fixed ordinary and normalized cells retain their ranks. Exactly the $m_0$ exceptional radial equations become automatic; the remaining scalar tests still have generic rank up to capacity, with positive space left since $N>m_0 L$. The dimension drop is
$$
 (a-s)(b-s)-(a-s-m_0)(b-s-m_0)-m_0
 =m_0(L-2s-m_0+1),
$$
exactly the compatible space dimension. For any two owners both pairs of marked spans are independent modulo the corresponding exceptional spans. Hence as in MULTICAST §4 a common annihilator is represented on each axis by combinations of exceptions only. Its off-diagonal coefficients vanish by the two-by-two minors of the weight matrix. Thus **every support of at least two owners** gives the full joint rank $m_0L$; this includes a support on which some $d_i$ are zero. Singleton support is excluded as in MULTICAST.

For $s\ge20$ the same replay checks
$$
 3(s+v_i)+M<b,\qquad (a-s-M)B_0>\Delta,\qquad
 2s+v_i+M-1<L/2,
$$
in the first inequality using the uniform upper bound for $v_i$, and $(m_0-1)(s+1-m_0)\ge2s$ on $4\le m_0\le M$. Also $2v_i\le P_i$ by the displayed incident count and $P_i\ge W$ whenever positive. These are the fixed-space, homogeneous prescription and small/large support gates of SIXTYFIVE and WIDE_FREE. For $m_0=1$ the single-exception computation suffices. For $m_0=2,3$, use the two-owner lower bound in FREE_M from $2v_i\le P_i$ and three-owner spanning as in WIDE_FREE; the $(m_0-1)(s+1-m_0)$ comparison is needed only from four onwards. This finishes all changed numerical and geometric checks, and MULTICAST §5 now proves the actual simultaneous rank. No exterior or sharing condition is left as an assumption of the width criterion.

## 2. Simultaneous full planes and long singleton selections

We next sharpen the moving-quotient test of TORUS §1.1. Use its genuine defect notation, in particular $J_i\subset S\cap T_i,\ m=\dim J_i>0,\ H=\dim S,\ w\le L$. Assume $m\le b-a$. Choose $a-2$ marked indices bearing their entire $m$-planes $J_i$, and $k$ further marked indices bearing one general contact direction each, with
$$
                        a-2+2(k-1)< b.
$$
Every singleton has nonzero first velocity by the true-dependence and STATIONARY_FOURIER argument of OLD_CODE_GROWTH §1, using the same hypotheses as there. Assume the labels outside the selected sets span both axes; it suffices that $N=r-a+2-k\ge b$.

The selected tangent lifts are independent modulo the **selected** radials. In a relation, project the first axis by the span of the $a-2$ full first marks. For any singleton, its first velocity remains nonzero modulo its own first mark in this quotient. Indeed its nonzero projective first velocity can be fixed before choosing the full labels; outside first marks span modulo its first mark and velocity, and every prescribed subset of $a-2$ has the same generic rank by permutation symmetry. Next its second mark avoids the span of the $a-2$ full second marks and the other $k-1$ singleton second marks and velocities. Fix the latter choices first. The spanning assertion and symmetry on the remaining indices give the avoidance since the displayed dimension bound is strict. These finite generic conditions coexist by irreducibility, as in OLD_CODE_GROWTH.

Now test the projected relation by a second functional killing just this span and nonzero on the singleton mark. The unprojected first velocities from full indices have second factors among the full marks, so their terms vanish. Modulo the singleton first mark the only remaining term forces its coefficient to vanish. Do this for all singletons. Their radial coefficients also vanish, by the same test and the nonzero projected first marks. The full batch alone is independent modulo its radials by the selected-plane argument of TORUS §1.1: first marks are independent, second velocities projectively span dimension at most $m\le b-a$ at any one mark, and the other selected second marks are independent modulo that velocity space and its mark. This proves the assertion.

Consequently, in addition to its original case, TORUS (1) holds for
$$
 N=r-a+2-k,\quad P_*=(H+\rho)w,\qquad
                 H+\rho\le(a-2)m+k .
$$
Indeed retain a basis of the projected image and $\rho$ extra lifts, form scalar relations and apply the moving-subspace correction just as there. Independence of selected lifts modulo selected radials makes the outside coefficient rank $\rho$; outside permutation symmetry makes it full spark. The moving cost is at most $(H+\rho)w$. No assumption of general contact planes is introduced.

## 3. Ordered products after arbitrary moving cuts

Use the setting, balancing, notation and proof of MIXED_GROWTH §§1–3, in particular $N\ge2\rho$. Here $q_0\le\lfloor E/b\rfloor$, $a_-\le a$, and $K_*\ge\lceil E/b\rceil$ are positive integer bounds. Define
$$
 B_n=\#\{(j_1,\ldots,j_n)\in\{0,\dots,q_0-1\}^n:\ \textstyle\sum j_i<a_-\}.
$$
In each ordered tuple of $n$ distinct columns choose $q_0$ forms per parent plane in joint linear general position. As in MIXED_GROWTH §4 this is simultaneous for generic owners, with separate choices for each tuple. The $B_n$ indexed products are independent by its triangular evaluation: annihilate the earlier forms in each slot, not the selected ones, and order by total index.

After arbitrary cuts of codimensions $h_i'$ as in MIXED_GROWTH §2, inside each chosen list span take a basis of the surviving subspace in echelon form with **last** nonzero index as pivot. At most $h_i'$ indices are unavailable. For tuples of surviving pivots of total $<a_-$ the products of basis elements are again independent: each expands into its own nonzero pivot product and products of strictly smaller total, all in the previous independent set. Missing any one index loses at most $B_{n-1}$ tuples. Thus the cut product rank $B'$ is at least
$$
 B_n\left(1-\frac{B_{n-1}}{B_n}\sum_i h_i'\right)_+ .
$$
This bound covers correlated cuts; a choice of pivots does not add parameters to the evaluation estimate (8) of MIXED_GROWTH, which concerns the whole product of the cut planes.

There is also a saving in the old-label support loss. Let $W'$ be the fixed minimizing subcode of dimension $v$ in that proof, and $S_0$ the support size of a general word of $W'$, so $Nv/\rho\le S_0\le N$. Conditioned on distinctness, each of these supported labels is lost to a chosen owner column with probability $n/b$; the label belongs to exactly one owner column. Evaluation (8), the product bound and $\mathbb E h_i'=H/b$ therefore give conditional expected dimension at least
$$
 \left(1-\frac{nH B_{n-1}}{b B_n}\right)\min(B_n,S_0)
              -nS_0/b-n K_* H/b .
$$
Put $T_*=(1-nH B_{n-1}/(b B_n))\min(B_n,N)-nN/b$. If $T_*>0$, the preceding lower bound is at least $T_*v/\rho-n K_* H/b$, since $\min(B_n,S_0)\ge(S_0/N)\min(B_n,N)$. This also holds at $v=0$. The averaging, iteration and minimization of MIXED_GROWTH now give for every $d>0$ with $d^n\rho<\pi T_*$,
$$
 d\left(1-\frac{\pi n K_* H/b}{\pi T_*-d^n\rho}\right)
 \le \frac{P_*}{b\rho} ,
$$
where $\pi$ is the distinct-tuple probability. Thus losses at supported owners are not charged a second time as a fixed cost.

## 4. Exact rational intervals

Use the contact flag, balanced graph projection, compressed Hessian and submersion steps of BALANCED_HESSIAN, HUNDRED and SIXTYFIVE. The following lists all modifications to their interval proof; local variables in fortyeight.py use a,A for $a_-,a_+$, x,z for the aspect bounds $x\le X\le z$, and Q,q for the lower and upper ratio bounds $Q_0\le Q\le q$.

* By HALL_WINDOW and the already closed small gaps, $D=c-L>D_0 b$ where $D_0=1/3$ for $x\ge4$ and $0$ otherwise. Thus also impose $q\le a_+/(2(1+(1-2/a_-)/z)+D_0)$ and $\xi=(E+\theta)/(ab)\le1/(2+D_0/(1+1/x))$, where $0\le\theta<1$ and $E+\theta=abL/(L+c)$. These caps preserve the bound $\eta\ge L/D$ in the earlier estimates. Any discarded zero-width ratio box is empty under the strict natural bounds or is just an excluded left endpoint when the splits use intervals open on the left and closed on the right. The test of §1 is $(q-s)((q-s)a_+L_++2W)\le MW$ since $Y/L=Q-s$, $L_+=1+z-2/a_+$. Apply FOLDED_CROSSES at $x\ge a_+$ and $q\le a_-/4$.
* In each balanced graph decomposition with $\ell\le E/B\le h_*$ and $B\ge B_*$, the largest block divided by $B$ is at most $\min(2,h_*/\lceil\ell/2\rceil+1/B_*)$. Therefore use $k$ divided by this upper bound in place of $k/2$ in (B) of BALANCED_HESSIAN. Both orientations use the same refinement.
* In the nodal calculation of SIXTYFIVE §4, allow every group count $t=2,\ldots,\lfloor V/2\rfloor$, distributing the same $V=\lfloor Q_0\rfloor+1$ nodes evenly. Then $g_0=V-t$, and replace $4-\beta_+$ by $t-1-\beta_+$ and $\lceil V/5\rceil$ by $\lceil V/t\rceil$. Indeed each group still has size at least two, all nodes are freely evaluable before sample conditions, and the endpoint at $b$ in LINEAR_MIXED (7) costs at least $(g_0-1-\beta-\sum_i(s_i-1))b=(t-1-\beta)b$. The replay clips a negative additive upper correction in $m/a$ to zero, so using $a_-$ as denominator is valid.
* In the mixed exit write $M_0$ for an upper bound on $m/a$, $h$ for $H/m$ as an upper bound. Require $M_0\le x-1$. Try $(u,k_*)=(0,0)$ or $(2,(x-1)/2)$ with $a_->h+u$. Choose
$$
                 \rho=\lceil (a-u-h)m+k_*a\rceil .
$$
In the first case use TORUS with $a$ full planes. In the second use §2 with $k=\lceil k_*a\rceil$, since $a-2+2(k-1)<b$, $H+\rho\le(a-2)m+k$, and $N\ge b$ by $r>ab/2$. With $r_*,\gamma,K_*$ as in BALANCED_HESSIAN (§5 uses $\gamma=1+1/x$ here), take
$$
 \begin{split}
 N/a^2&\ge n_*=r_* x-k_*/a_-,\\
 \rho/a^2&\le\rho_*=(1-(h+u)/a_+)M_0+k_*/a_-+1/a_-^2,\\
 H/b&\le H_0=hM_0/x,\qquad
 P_* /(b\rho)\le U_*=\gamma\left(1+\frac{hM_0}{(a_--u-h)M_0+k_*}\right).
 \end{split}
$$
Require $n_*\ge2\rho_*$. Take $q_0$ and $\pi_0$ as before. Compute $B_n$ by inclusion-exclusion, and use in the same strict $\epsilon$ test
$$
 T_0=(1-nH_0 B_{n-1}/B_n)\min(B_n/a_+^2,n_*)-n/a_-,
 \qquad A_0=n K_* H_0/a_-^2 .
$$
At a successful test these bound $T_*/a^2$ below (use $N<ab$) and $nK_*H/(ba^2)$ above. The contradiction follows from §3 by taking $d^n=(1-\epsilon)\pi_0T_0/\rho_*$ as in BALANCED_HESSIAN.

**C.** Run python3 fortyeight.py with assertions enabled. The construction comparison loops check 395 parameter groups including the second step at 15. The cover has 1,439 aspect/axis leaves; the 396 marked Q_split each check 16 successive subintervals and the five low_split leaves split the first layer at $8/5$. Thus this is an exact verification of analytic comparisons, not tensor sampling. No defect can occur on any of the boxes. Full actual critical rank yields the integer-grid witness by the nonzero literal-minor interpolation in the earlier proofs. **O:** This manuscript alone does not establish the smaller first axes or formal verification.

Frozen integration inputs: [HALL_WINDOW](HALL_WINDOW.md) of this packet, SIXTYFIVE at `1660eff1a996e3ec08a68beabc19a621409667b0`, HUNDRED at `43bae3607abe7242e4c23cc53e7fd4f7fe8072a9` and BALANCED_HESSIAN at `141001c10a68f0a6627a01fb447b7a6a893048dd`.
