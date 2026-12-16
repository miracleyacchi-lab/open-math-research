# Low-rank pivots, larger clusters and the first-axis cutoff 65

**M+C.** In strict rectangular H3 every $a\ge65$ gives full genuine critical tangent span and the integer-grid witness. This extends BALANCED_HESSIAN and HUNDRED, with all their inputs at e4a9da0519249347ba7059daf27d2121e06b2634. Additional paths under Friedland/Workstreams/RECT-H3 there: 2026-12-15/all-equality-and-negative-transfer/NEGATIVE_TRANSFER.md and 2026-12-16/five-rows-and-third-width/TORUS_HIGH.md, together with 2026-12-16/seven-eight-closure/LINEAR_MIXED.md §2.2.

Only $65\le a\le99,\ b<400a$ remains by the prior first-axis and outer-width theorems. Retain the reductions and notation of BALANCED_HESSIAN, notably $c>L,\ sL<E<(s+1)(L-s),\ 2s+1\le a,\ s\le49,\ W=s(s-1),\ Y=E-sL,\ r>ab/2$. We give all changes needed to the exact replay.

## 1. A stronger universal submersion lemma

Consider the auxiliary map of DUAL_SUBMERSION on $R_0$ generic marked pairs of sizes $d_1\le d_2$, $R_0<d_1d_2$. Let $k_0\in[0,d_1)$ be the real solution of $k_0(d_1+d_2-k_0)=R_0$. For every positive integer $e\le k_0$ the differential is surjective at **every** full-spark list of coefficients of dimension $e$.

If not, a nonzero annihilator $F$ sends each coefficient to a bilinear form vanishing at every marked pair and separately singular at its paired mark. Every nonzero such form has rank $>k_0$ by the scalar incidence in DUAL_SUBMERSION. Order the coefficients by nondecreasing image rank; the first $e$ form a basis by full spark. Their last rank $k$ exceeds $k_0$ since the map is nonzero. In this basis the first $e$ image matrices specify the map. The cost per pivot matrix of rank $h$ is at most $h(d_1+d_2-h)-2h$ relative to its mark, since its paired mark belongs to the product of kernels. This also holds for rank zero. Rank $d_1$ cannot occur by separate singularity. Thus $0\le h\le k\le d_1-1$ and this cost is at most $k(d_1+d_2-k-2)$ by monotonicity. On each remaining mark the projective coefficients cost $e-1$ and the singularity costs at least $2k$. We may ignore all further radial constraints after retaining the rank bound. For precision, stratify by the ranks and the finite orderings; the incidence uses the pivot image matrices and remaining projective coefficients as variables, so no cost for a basis of the original coefficient space is needed. Dominance requires
$$
 (R_0-e)(2k-e+1)\le e\,k(d_1+d_2-k-2),\quad\text{i.e.}\quad
 R_0(2k-e+1)\le e[k(d_1+d_2-k)-e+1].
$$
The difference of left and right in the last inequality is strictly positive already at $k=k_0$ and increasing thereafter, since $2R_0-e(d_1+d_2-2k_0)>0$. This is impossible.

Consequently in the replay both old-count tests may take the lower bound $t$ on $k_0/a$ itself as the submersion coefficient $D_*$, with the corresponding old-count fractions in BALANCED_HESSIAN and HUNDRED. Indeed $ta$ is below the smaller axis if needed: in the reduced sizes $(a-1,b-1)$, the smaller root is below $a-1$ since $r-1<(a-1)(b-1)$, and $t$ comes from $ta(a+b-ta)<r-1$ with $0<t<1$.

In the compressed Hessian step retain the sharper error $\lfloor h_1/G\rfloor\le D_* a$ for a small plane of dimension $h_1$. The two sufficient comparisons for excluding $m\ge h_1$ become
$$
 \frac{h_*\lambda}{2}>\frac{h-1+1/G}{a},\qquad
 \frac{h_*^2}{2}>\frac{(h-1)M_0+D_*}{a}.
$$
Use the former if $\lambda m\le h_1$, the latter otherwise, in the lower bound $T'\ge h_1\min(\lambda m,h_1)/2$. The corresponding full-plane estimate is unchanged.

## 2. One private donor down to eight

Use the $q=1$ construction in HUNDRED §1 when
$$
 s\ge8,\quad J=L-Y>Y,\quad R=Y\le s(s+1),\quad G=J-R\le2W .
$$
Here $R$ again denotes the remainder, not the critical rank. For $s\ge30$ this is NEGATIVE_BEYOND itself. For $20\le s<30$ the 14-template proof in HUNDRED applies provided that, when there are tiny bins, $R<W$. We will only invoke this statement when $L\le2s(s+1)+1$ or $Y<W$; either ensures that implication since $G>W$ for a tiny bin. If $a<3s+2$ use the other rectangle test of NEGATIVE_BEYOND §5 as there: $b>L-3s$, and all the projected second vectors fit by $r-N\le L-4s$.

For $8\le s\le19$ one has $W\ge56$ and $a\ge3s+2$. The same genuine template argument works with **19** ordinary templates per target. Without tiny bins the placement is immediate as in HUNDRED: $W+s(s+1)+1\le 3W$, with at most three free units, and at most five ordinary tiles. With tiny bins $R<W$, $z_i\le2$ and $d_i\le2W$. For $R\ge16$ the excess $Y'=R-3-2(R+1)/W$ is at least $.76R$, and the ratio of consumed excess to the available last-bin bound in HUNDRED is at most
$$
 \frac{57}{109}\cdot\frac{19}{16\cdot .76}<.83.
$$
As $u/n\le1+(W+2)/(W-2)\le1+58/54$, there are at most $1+(1+58/54)/.17<14$ complementary pieces at any bin. For $R<16$ there are still at most ten. Adding at most four final tiles and two free units gives the claimed bound. Greedy bridge placement needs $p-B>38$ in the notation there. Since $u>J-2$, $p-B\ge u/2$ suffices from $s=9$; for $s=8$ use $c/L=ab/(E+\theta)-1>2$ with $0\le\theta<1,\ ab/L\ge a/2$ and $E<9L$ to get $u>2(J-1)-1$. The sum of forbidden degrees for actual sources is at most $10+39<c$.

Here we need not bound $r-N$ by $L-4s$. In the projected first and second axes the **sum of squares** of rectangle sizes is at most
$$
          (s+1)^2+19s^2+9\le(a-s)(b-s).
$$
Indeed through $s=11$ use $54^2$ on the right. From $s=12$ use $a+b\ge s(s+1)+3,\ 65\le a\le b$ to bound the right below by $(65-s)(s^2-62)\ge46(1-62/144)s^2$. Each rectangle size is at most $(a-s)/2$ so NEGATIVE_TRANSFER's independent-rectangle criterion applies directly. The count $r-N\le21s+4$ still gives $N>ab/2-21s-4>\max(4a-6,2b+4)$; there is at most one private lift. The rest of the normalized proof and its actual-rank conclusion apply without alteration.

## 3. Reopening the width criterion

For the present $65\le a\le99$, $s\ge13$, the WIDE_FREE proof gives H3 under
$$
   Y^2+2WY\le M LW,\qquad
   M=\begin{cases}s-8&13\le s\le15,\\s-6&16\le s\le24,\\s-2&25\le s\le49.\end{cases}
$$
We check all changed gates; the actual columns and the exterior incidence are those of MULTICAST, FREE_M and WIDE_FREE as used in BALANCED_HESSIAN §1.

**Smaller residuals.** When $Y<W$ and $L\le2(W+Y)$ use §2 above (indeed $J>W>Y$). Otherwise $L>2(W+Y)$, $W\ge156$, $b>W$. Use the same one-exception packing. For $1\le Y<20$, $v/c<(Y+1)/(2(W+Y))\le20/350$ and the active fraction is below $29/175$. The shortfall chains consume less than $(1/3+20/350)c$ templates in the odd case, less than $(1/2+20/350)c$ in the even case. Thus the bounds for short templates in the odd case and full templates and untouched inactive owners in the even case still hold. The clean assignments for both $Y<20$ and $20\le Y<W$ hold since $8(L/20+1)+11<c$. For one exception only, the fixed vectors of each owner need to be independent in the second axis, with at most $s+1+v_i+5\le6s+6<b$ of them; two owner spans modulo the exception are independent since $2s+1\le a\le b$. The stronger $b/4$ bound in MULTICAST is not needed for §4's single-exception projection (there is no three-owner test). The same exterior estimate $N-2aK>2L$ follows from
$$
 N-2aK>.3ab-2a-(.1L+7)s-4,\qquad ab/L\ge\max(65/2,s+1/2),\quad L>2W,\quad 2a\le L+2 .
$$
Also $K>2$ may be taken as $L/20+1$, and $f(2s)-E>(s-6)L>L+K+2$.

**Main cap.** Take $Y\ge W$ so $L>2s^2,\ b\ge L-97$. First use the indicated cap for $s\le24$ and $M=s-9$ for $s\ge25$. Let $1\le m_0\le M$ be the actual cluster exception count and $K=ML/Y+1$. The residue condition of FREE_M follows at the chosen cap by $ML/Y\ge Y/W+2$, with the optional remainder placed first as in FREE_M. The cluster count is $>Y/(2M)>10$, and the forbidden sum $8K+2Y/W+9<L<c$ follows from $K\le L/(s-1)+1$. As in WIDE_FREE,
$$
 (r-N)/L\le[(2K+Y/W+4)s+m_0+3]/L
 \le (2s-11)/(s-1)+7s/(2s^2)<2,
$$
using $M\le s-6$. For the joint image, a fixed owner's active ordinary groups have at most $v_i\le(4+Y/W)s$ labels. Since $Y<L-s(s+1)$,
$$
 s+m_0+v_i+5 \le 6s-1+Y/(s-1)<5s-3+L/(s-1)< b/2 .
$$
The homogeneous capacity is at least $7b/2>2L$. The union of three owners' second lists and all exceptions takes at most
$$
 3(s+(4+Y/W)s)+M\le16s-e+3Y/(s-1)<13s-e-6+3L/(s-1)<b,\qquad e=s-M.
$$
For the last comparison use $L>2s^2,\ b\ge L-97$, $e=8$ at $13\le s\le15$ and $e\ge6$ thereafter. Thus the same three-owner independence test works. Also $2s+v_i+m_0-1<L/2$ by $2s+v_i+m_0-1\le7s-7+Y/(s-1)<6s-9+L/(s-1)$, and $2v_i\le P_i$ as in FREE_M. The small-support and large-support tests work because $(m_0-1)(s+1-m_0)\ge2s$ for $4\le m_0\le s-6$. All of these are the actual inequalities used in place of the convenient $b/4$ sizing bound.

For the exterior test it suffices, exactly as in WIDE_FREE, that
$$
                  ab/L-a(2M/Y+2/L)>s+M+4.
$$
For $13\le s\le15$ the left exceeds $65(1-97/338-14/156-2/338)>26$. For $16\le s\le24$ it exceeds $65(1-97/512-1/12-2/512)>46$ using $2(s-6)/W\le1/12$. For $s\ge25$, use $ab/L=a(1-(a-2)/L)$ and $2M/Y\le2(s-9)/W$; the lower comparison $a(1-a/L-2(s-9)/W)$ increases from $a=2s+1$ to $99$. Its loss from $2s+1$ at the left endpoint is at most
$$
          (2s+1)^2/(2s^2)+2(2s+1)(s-9)/W<6.
$$
This gives the required strict bound $2s-5$. Finally $f(2s)-E=sL-4s^2+2s-Y>(s-3)L>m_0L+K+2$.

**Raising the last cap.** Suppose now $s\ge25$ and the previous criterion at $s-9$ fails. Then $L>Y>(s-11)W\ge8400$ by $L>Y$ and $Y^2+2WY>(s-9)LW$. With $M=s-2$ we have $K\le2L/W+1$, and
$$
  (r-N)/L\le5/(s-1)+(7s+1)/L<.23 .
$$
The cluster count and clean matching follow as before. Now $s+m_0+v_i+5\le6s+3+L/(s-1)< b/4$, the homogeneous capacity is at least $3(3b/4)>r-N$ since $a-s-m_0\ge3$, and $(m_0-1)(s+1-m_0)\ge2s$ still holds up to $s-2$ by the endpoints. The support and fixed-space arguments thus persist. Also $f(2s)-E-M L>L-4s^2>K+2$.

For the tighter exterior count we need $N>m_0L+2aK+b$. The function $a(1-(a-2)/L-2K/L)$ increases over $2s+1\le a\le99$. At $2s+1$ the two losses are at most
$$
 \frac{(2s+1)(2s-1)}{L}<.30,\qquad
 (2s+1)(4/W+2/L)<.353
$$
by $L>(s-11)W$. Thus $ab/L-2aK/L>2s+.347$. Since $E/L<s+1,\ (r-N)/L<.23,\ m_0\le s-2,\ b/L\le1$, this proves the required estimate. In both cap arguments $N>4a$ follows from $K>2$. This completes the width proof.

## 4. Five nodal groups at variable width

Use LINEAR_MIXED §2.2 and TORUS_HIGH §1, without assuming their numerical ranges. In the notation of BALANCED_HESSIAN §5, take $V=\lfloor Q_0\rfloor+1$ whenever $V\ge10$. Divide these nodes evenly among five groups. Here $V\le\lfloor r/c\rfloor+1$, so the same symmetric saturation and sample arguments apply. Set $g_0=V-5$, $N_1=a_++g_0-1$,
$$
 C_0=(a_+-2)(a_+-Q_0(1+(1-2/a_-)/z))+N_1,\quad
 \beta_-=\max(0,a_-/(q+1/(a_-L_-))-2-1/x),\quad
 \beta_+=a_+/Q_0-2-(1-2/a_-)/z.
$$
The bounds on $\beta=c/b-1$ follow from $c/b=a/(Q+\theta/L)-L/b$. The quantities $N_1,C_0$ are upper bounds for their counterparts there. With $u=b-k$ for the polynomial normal rank $k$, the concavity argument of (7) in LINEAR_MIXED bounds
$$
 u<U=\frac{C_0}{g_0-1-\beta_+}
$$
provided $g_0-1>\beta_+$, $(4-\beta_+)a_-x\ge C_0$, $U<a_-x$, and $(\lceil V/5\rceil-2)U\le\beta_-a_-x$. Indeed the minima vanish at $U$ and the endpoint $b$ costs at least $(4-\beta)b$, just as there; $U$ need not be rounded. Since the actual slice rank $z_1$ has $k-z_1\le N_1 k/r$ and $m\le L-z_1$, the additional initial bound on $m/a$ is
$$
                1+\big(U+N_1/(a_--q(1+1/x))-2\big)/a_- .
$$
The numerator in the correction is positive (already $U>2$ from $V\le50$ and the old-count bounds). No assumption on a generic configuration of the actual contact planes is made.

**C.** Run python3 sixtyfive.py with assertions enabled. In addition to the earlier tests it applies the width gate as in HUNDRED §2, now with §3's cap, and the §2 short-bin gate for $s\ge8$ when $L\le2s(s+1)+1$. On $65\le a\le99,\ 1\le X\le400$ there are 695 successful boxes: 98 empty, 230 width, 10 short-bin, 177 submersion, 179 mixed and one $Q$ split. Together with the archived outer width and the first-axis results above, this proves the full tangent conclusion from $a=65$ and hence the grid statement by the same literal-minor interpolation. **O:** Smaller first axes are not covered by this manuscript alone.

Frozen companion files: BALANCED_HESSIAN.md at `141001c10a68f0a6627a01fb447b7a6a893048dd`, HUNDRED.md at `43bae3607abe7242e4c23cc53e7fd4f7fe8072a9`.
