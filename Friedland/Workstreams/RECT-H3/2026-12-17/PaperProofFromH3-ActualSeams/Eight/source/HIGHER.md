# Moving the annihilator at full support and arbitrary reserve heights

**M+C.** For all strict H3 parameters with
$$
                       a\ge9,\qquad b\ge65,\qquad E\le3b
$$
the actual critical tangent rank is $abc$ and the bounded integer witness exists. The scalar tests and the quotient realization of §§1–3 are valid for arbitrary height; they do not require an integral canonical budget. Apart from the preceding theorem through $E=2b$, the only finite verification needed for this statement compares integers in a bounded set of parameter intervals.

Use $L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ f=E-L,\ Q=E/L$. After the known short, diagonal, small-normal and AXIS_SUM cases take $D=c-L>0$, $f\ge10,\ L<f^2-2f$. The further notation $U=L/D,\ \gamma=c/L,\ \alpha=1-1/\gamma,\ u=Q-1>0$ is used throughout.

Dependencies: SECOND.md (split scalar reserve, especially §§1–3). All other references are under Friedland/Workstreams/RECT-H3 at f70b09a79db95ca44c55c0a1eed4457b3b448250: 2026-12-16/half-billion-and-middle-strips/FOLDED_CROSSES.md, 2026-12-16/half-anchor-width-free/CHARGED_SCHUBERT.md, 2026-12-16/affine-fiber-and-split-global-ranks/CONTACT_FLAG.md, 2026-12-16/exact-contact-flags-and-additive-band/EXACT_CONTACT_FLAG.md, and 2026-12-15/uniform-gale-rank-four-exclusion/HIGHER_RANK.md. All geometric arguments are in characteristic zero.

## 1. An actual movement charge even when the support is full

Use the genuine generic-defect family of CONTACT_FLAG. For a fixed generic pair configuration let $T_i$ be the projected pair tangents and $K_i=T_i^\perp$. Write $P$ for the Gale support, $p=\dim P\le c$, $\nu>0$ for actual tangent corank, $S=\sum J_i,\ H=\dim S,\ Z=S^\perp,\ p_Z=E-H,\ g=\dim(Z\cap K_i)=p_Z-w$. Put $m=\dim J_i>0$, $m+j=L-w$ with $j\ge0$, $w>0$. Here $P\subset Z$, and $p-\dim(P\cap K_i)=w$ at either support, as $c-w>1$; if $p<c$ then $P=Z$.

For variations of the Gale matrix and kernel tuple at fixed pairs, HIGHER_RANK gives the exact support differential rank
$$
                           \nu+rw-cp .
$$
Indeed its lift space has dimension $\nu+(r-c)p$ with kernel $r(p-w)$, and these are realized derivatives of the actual support. Work on the simultaneous smooth constant-rank open, so the pair configuration, all $T_i,K_i$ stay fixed while $P,Z$ vary in the flag $P\subset Z$. Even if $P$ is full ($p=c$), the space of motions of $P$ at **fixed** $Z$ has dimension at most $p(p_Z-p)$. The moving $Z$ therefore has differential rank at least
$$
               \nu+rw-cp-p(p_Z-p)=\nu+rw-cp_Z ,
$$
where $(c-p)(p_Z-p)=0$. If auxiliary contact data are included in taking the smooth open, its projection to the original generic Gale and kernel bundle is dominant and submersive at a general point by generic smoothness, so these fixed-pair variations still lift.

Take $3\le k\le a$, $b>2k-2$, and suppose the full-domain records of SECOND §1 are dominant under its allowed reparametrizations. Put
$$
 \eta=\begin{cases}
    1 &m+j\le b-k\ \text{or}\ E\le2(L-1),\\
    (b-2k+2)/(b-k+1)&\text{otherwise}.
 \end{cases}
$$
Then the following inequality is necessary at either support:
$$
          \eta k(L-w)g+\max(0,1+rw-cp_Z)\le p_Z H.             \tag{1}
$$

Indeed in FOLDED_CROSSES §3 the two upper bounds on fibre dimension over general records for the possible $Z$ are $p_ZH-k(L-w)g$ when $m+j\le b-k$ and $p_ZH-k(L-w-k+1)g$ in general. For the first bound the independent-lift property at the genuine generic point remains open during the motions just considered. For the second use $L-w\ge b-k+1$ in the other case. At $E\le2(L-1)$ there is no shared-cell discount by the dual argument of SECOND §1. Each fibre bound is invariant under the allowed groups, so dominance transfers it. Compare with the differential rank just proved to get (1).

## 2. Scalar consequences

Set
$$
        C_1=\frac{Q^2}u,\quad C_2=Q+\frac{1+U}u,\quad
        C_3=1+u(1+U)+1/u,\quad C=\max(C_1,C_2,C_3).
$$
The following tests are sufficient for arbitrary parameters:
* For $m+j\le b-k$, a defect requires $k<C$. If also $u\ge1$ and $\lceil E/(b-1)\rceil\le k+1$, it requires
$$
                  k<Q+1+\max(U,1/u).                          \tag{2}
$$
* For $m+j>b-k$, a defect requires $\eta k<C$. If $u\ge1$ and
$$
               u/U-1\ \ge\ \frac{a+k-3}{L}(u^2-1),             \tag{3}
$$
it requires $\eta k<C_1$.

To prove these claims put $x=w/L\in(0,1)$, $y=g/w$. FOLDED_CROSSES §4 gives $y>u(\gamma-1)/(\gamma-x)\ge u\alpha$ by retaining the positive corank. If $y\ge u$, (1) gives
$$
 \eta k\le \frac{(1+y)(Q-x(1+y))}{(1-x)y}
       \le Q(1+y)/y\le C_1 ,
$$
strict in the final bound since $y=u$ incurs a positive charge by $r\ge cQ$. If $y<u$, use $1+rw-cp_Z\ge1+cw(u-y)$ to get
$$
 \eta k<F(y)=\frac{(1+y)^2}{y}
        +\frac{(u-y)(1+y-\gamma)}{(1-x)y}.                     \tag{4}
$$
When $1+y-\gamma<0$, replacing $x$ by zero gives $F(y)\le Q+\gamma+(Q-\gamma u)/y$. At $u\alpha,u$ the last expression gives $C_2,C_1$, so these bound it on the interval. Otherwise $1-x>(\gamma-1)(u-y)/y$, so $F(y)\le1+y/\alpha+1/y$, a convex function with endpoint values $C_2,C_3$. This proves the common bound.

For (2) we have $m\le b-k\le b-1-\lceil E/(b-1)\rceil+2$, so EXACT_CONTACT_FLAG §3 gives $p_Z/w\ge Q-m/D$. Thus $(u-y)/(1-x)\le U$. In the nonnegative-sign case of (4) this gives $F(y)\le 2+y+U\le Q+1+U$. In the negative-sign case $C_2\le Q+1+U$ when $u\ge1$. Since $C_1=Q+1+1/u$, (2) follows. Finally, if $m+j>b-k$, then $x\le(a+k-3)/L$, and
$$
               F'(y)=\frac{u/U-1+x-xy^2}{(1-x)y^2}.
$$
Under (3) this is nonnegative for $y\le u$. Hence $F(y)\le F(u)=C_1$, proving the second refinement.

## 3. An actual full-record test at arbitrary height

Use the split scalar reserve of SECOND §§2–3 with the following replacements. Put $B=b-k$ and take
$$
 0\le t\le a+k-2,\quad E'=E-t,\quad
 h=\lceil E'/B\rceil\ge2,\quad
 p_0=\max\{k,\ h+(h-1)(k-h)_+,\ t-k+1\}.
$$
A sufficient criterion for the required dominance is
$$
 p_0<a,\quad p_0k-k\ge t,\quad T=\lfloor B/h\rfloor\ge k,\quad
                   (a-p_0)T\ge(a-1)k-t .                     \tag{5}
$$
Here $p_0$ is a number of base rows, unrelated to the support dimension $p$. There is no divisibility assumption.

Keep the scalar reserve and its normalization as in SECOND; choose arbitrary general images of the first $k$ core rows as $B$-planes in $V'$ of dimension $E'$. For $k<h$ append general planes through row $h$. The first $h-1$ form a direct sum, and we write
$$
 V'=V_1\oplus\cdots\oplus V_{h-1}\oplus D_0,\qquad
 \dim D_0=E'-(h-1)B\in[1,B].
$$
Take $F_h:Y_0\to V'$ an isomorphism onto the $h$th plane, projecting onto $D_0$ by $P$. For each $\ell<h$, projection of $F_h|_{\ker P}$ onto $V_\ell$ is injective by generality (the $h$th plane is disjoint from the sum of the other $h-2$ planes). Extend that projection to an isomorphism $F_\ell:Y_0\to V_\ell$. Then the products
$$
                     (e_h-\sum_{\ell<h}e_\ell)\otimes v,
                  \qquad v\text{ in a basis of }\ker P
$$
span the first kernel. The maps together are onto.

For each further marked row $i>h$ choose projection $P$ and arbitrary general blocks onto the $V_\ell$. This still realizes general image planes for fixed $P$. Join its map to $F_h$ by a sequence of $h-1$ changes, one block at a time. Use $h-2$ private intermediate rows, with the marked row as endpoint. At each step between consecutive rows indexed $v_1,v_2$, the difference map is $F_\ell A$ for a general endomorphism $A$ of $Y_0$; the eigenbasis of $A$ provides the $B$ new products
$$
                      (e_{v_2}-e_{v_1}-\lambda e_\ell)\otimes v,
                                  \qquad Av=\lambda v .
$$
The simple-spectrum conditions are simultaneous nonempty opens because the destination blocks vary freely over the fixed initial maps. Projecting to each new row proves independence in this order. This uses $h+(h-1)(k-h)_+$ rows. Complete unused base rows by zero core maps with their coordinate products.

The scalar kernel products of SECOND §3.1 use $p_0$ base rows, with $t\le p_0+k-1$. The lift of §3.2 now takes $h$ slots per unmarked scalar product. For $x=e_j+x_0$ the map
$$
       (v_1,\ldots,v_h)\longmapsto
                   \sum_{\ell=1}^h (F_{x_0}+\lambda F_\ell)v_\ell
$$
is onto for general $\lambda$ by the leading term from $F_1,\ldots,F_h$. The independent-slot open is nonempty by (5), and prescribing on row $j$ the values $\lambda F_\ell v_\ell$ gives the corresponding radial products and the lift $x\otimes(y-\sum v_\ell)$. The joint dominance, basis and total kernel count are exactly as in SECOND, with no claim of independently sampled genuine tangent images.

## 4. Uniform proof through the third width

Use SECOND for $E\le2b$, and take $2b<E\le3b,\ a\ge9$. First suppose $b\ge350$. Put $z=E/b\le3$. Then
$$
 U<\frac{z+1/b}{a-2z-2/b},\qquad Q=z/(1+(a-2)/b),
$$
by the critical floor. We take $t=0$ throughout this part.

**Case $a\le b/4$.** Take $k=5$. We have $Q>1.6$, $U<(3b+1)/(3b-2)<1.003$. If $Q<2$, then $z<2.5$, so $U<.63$. Thus $C_1<4.27$, $C_2<2+1.63/.6$, $C_3<1+1.63+1/.6$. Even multiplying the maximum by $(b-4)/(b-8)<1.012$ gives less than five.

If $Q\ge2$, then $\lceil E/(b-1)\rceil\le4$. The small-case bound (2) is at most
$$
      \frac{3b}{b+7}+1+\frac{3b+1}{3b-2}<5 .
$$
For the large case (3) holds: if $U\le1$, use $(a+2)/L<.26<1/(u+1)$; if $U>1$ then $a=9,\ z>3-1/b,\ u>1.93$ and the left side exceeds $.92$, whereas the right side is at most $33/(b+7)$. Thus $\eta k<C_1\le4.5$, again impossible. In every case $h\in\{3,4\},\ p_0=7,\ T\ge86$, so (5) holds even at $a=9$.

**Case $a>b/4$.** We have $a\ge88$ and $U<.04$. If $Q\ge1.25$, use $k=7$. The common bound is at most $6.25$ by convexity at the endpoints $u=.25,2$ with $U=.04$. Multiplying by $(b-6)/(b-12)<1.018$ still gives less than seven. Here $h\le4,\ p_0\le13,\ T\ge85$, enough for (5).

If $Q<1.25$, then $a>.6b$ because $E>2b$. Take $k=\lceil2\sqrt b\rceil<.11b$. Here $1/u<\sqrt L<\sqrt{2b}$, so $C<2.5+1.04\sqrt{2b}<2\sqrt b$, and $E\le2(L-1)$ removes the large-case discount. Also $E<2.5b$ gives $h=3,\ p_0=2k-3<.22b,\ T>.29b$. Consequently $(a-p_0)T>(1-.22/.6)a\cdot.29b>ak$, proving (5).

**Finite interval comparison.** For $65\le b<350$, $9\le a\le b$, take each integer $2b<E\le3b$ after the earlier $f\le9$ and $L\ge f^2-2f$ cases. Use the exact critical interval of SECOND §6. The script higher.py compares the scalar tests at its smallest $c$, since $U$ decreases in $c$ and (3) can only improve. Use denominator $LfD$ for all bounds; (3) after clearing denominators is $fDL-L^3\ge(a+k-3)(f^2-L^2)$. The script searches for $k,t$ meeting (5) with both scalar alternatives contradicted. It uses no sampled rank or floating point arithmetic.

The replay passed all 13,616,897 nonempty intervals, representing 509,632,671 integer triples. The found heights $2,3,4$ occurred in 51, 12,766,241 and 850,605 intervals, respectively. This finite comparison validates only the parameter choices; the general geometric proof supplies their actual tangent rank.

Thus the indicated range is covered. A nonzero maximal literal tangent minor has integer coefficients and degree at most $2abc$, giving the bounded witness by interpolation. **O.** The criterion does not by itself decide all lower first axes, $b<65$ or $E>3b$.

