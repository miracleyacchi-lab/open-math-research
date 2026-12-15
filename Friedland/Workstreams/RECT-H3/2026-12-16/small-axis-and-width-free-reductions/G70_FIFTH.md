# A fifth of the middle width by asymmetric exchanges and signed square-root offsets

**M.** In the strict H3 range, for every
$$                    a\ge5,\quad b\ge40000a,\quad 1\le t=c-L\le b/5 $$
the genuine critical tangent spaces span dimension $abc$, giving the H3 grid witness. Use the preceding linear-width theorem for $t\le b/20$. We prove the rest here. As there, the only geometric inputs are SECTOR.md §§1–3 of the pinned all-large-first-axes package and the cubic-root theorem on original normalized tests. In particular the ordered packet arithmetic below is used with nonempty rank opens at every receiver, not as a substitute for tangent realizability.

## 1. Parameters and a prefix estimate

Write $R=am+h,\ 0\le h<a,\ D=2m-b,\ z=D/m,\ r=t/b,\ y=t-2D$. Assume $1/20<r\le1/5$. Set $M_i=m+u_i$ with integer offsets summing to $h$, $d_i=D+u_i+u_{i+1}$, $\ell_g=c-M_g-M_{g-1}$ and $K_g=b-M_g$, cyclically. Use the exact supplies $S_i=M_i d_i$ and demands $X_g$ of the preceding proof (distribute $\sigma$ to within one). Write
$$
 \mu=R/a,\quad \delta=2\mu-b,\quad \tau=c-2\mu,\quad
 \kappa=b-\mu,\quad e_i=M_i-\mu.
$$
We have the exact formulas
$$
 S_i=\mu\delta+\delta e_i+\mu(e_i+e_{i+1})+e_i(e_i+e_{i+1}),
 \qquad
 X_g=\mu\delta-\tau e_g-(\kappa-1)(e_g+e_{g-1})
       +e_g(e_g+e_{g-1})+\epsilon_g,\quad |\epsilon_g|\le1.
$$
The floor/ceiling bounds $bt/(2L+t)-2<D<bt/(2L+t)+2/a$ give
$$
 D\ge970a,\quad m\ge20000a,\quad z\le .167,\quad
 0<\tau/\mu\le r+2(a-2)/b,\qquad y\ge .045D.
$$
For the last bound use $t\ge2D$ and $y>t^2/(2L+t)-4/a$. If $r>.15$, also $D\ge2780a$. In particular $\mu/m\le1.00001$, $\delta/m\le .168$, and $\tau/m<.201$.

Initially send each donor's labels as evenly as possible to its $l$ consecutive targets $i+2,\ldots,i+l+1$ modulo $a$, with $l=3$ if $a=5$ and $l=4$ otherwise. Call the weighted column shortfalls $F_g$. For any cyclic interval $I$ of targets, letting $P$ bound the absolute sum of $e_i$ over any cyclic interval of owner indices, and $A=\max_i|e_i|$, we have
$$
 \left|\sum_{g\in I}F_g\right|\le 4.5mP+4aA^2+a+6d_{\max}. \tag{2}
$$
Indeed replace the preliminary counts by exact $M_i/l$. Over $I$ their column weights are an average of $l$ shifted sums of $S_i$. The linear terms then cost at most $(\tau+2\kappa+\delta+2\mu)P\le4.5mP$. The quadratic terms cost at most $4aA^2$, and the $\epsilon_g$ at most $a$. Rounding these equal fractions changes the sum by at most $6d_{\max}$ since only rows crossing one of the two interval boundaries matter, at most $2(l-1)$ such rows, and any subset of one row has rounding error at most one when $l\le4$.

Use a spanning path of the consecutive target cycle. The exact weighted corrections across its cuts are the signed sums of $F_g$ on the corresponding intervals, since $\sum F_g=0$. In each exchange all changes are within the same donor row between neighboring permitted targets. The changes are superposed on the initial counts; only final nonnegativity and cluster sizes are needed. No correction has to be a separate physical perturbation.

## 2. Five owners: favor the endpoint cells

For $h=0$ use G49B. For $h>0$ use the four words and paths of the preceding proof, now with $y$ large. Then $0\le d_i-D\le2$, $|X_g-S_i|\le6.25m$ for all $g,i$: here more directly $|e_i|\le2,\ |e_i+e_{i+1}|\le2$ since the adjacent sums are in $[0,2]$, so the displayed expansions give even $|X_g-S_i|<5m$. Take the smaller side of each path cut, at most two targets. The preliminary rounding error there is at most $6d_{\max}$. Thus every signed correction has magnitude at most $14m$.

Orient an edge $g\to g+1$ in cyclic order regardless of the sign of the required weight $C$. The common donors are $i=g-3$ and $j=g-2$ and have sizes differing by one. Choose integers $x,v$ satisfying $d_i x+d_j v=C$, with
$$
              -2D/3\le x<-2D/3+d_j .
$$
This is possible by the unit size difference. Then $|x+v|\le14m/D+1$. Move $x$ labels of $i$ and $v$ of $j$ in the indicated direction, with signed counts.

Each donor's three targets have two endpoint cells and a middle cell. On this edge the positive possible losses at the two middle cells are $x$ and $-v$, each at most $D/3+14m/D+3$, while those at the two endpoints, $-x$ and $v$, are each at most $2D/3+14m/D+3$. Only middle cells may be charged twice. Thus all counts after correction are at least
$$ m/3-2-2D/3-28m/D-6>.215m $$
by $D\ge4850,\ z\le.167,\ m\ge100000$. Meanwhile $\ell_g\le\tau+4<.202m$, and $\ell_g-d_i\ge a-2+y-4\ge4$. This asymmetry avoids a full $D$ rounding loss at a twice-used cell.

## 3. At least six owners: alternating jump sizes

Use $B=\lfloor\sqrt D/3\rfloor$, $D\ge5820$. We make the jumps
$$             J_i=d_{i+1}-d_i=u_{i+2}-u_i,\qquad 0\le i<a $$
alternate, in this **linear** order, between a large magnitude in $[B-4,3B+4]$ at each even index and a small magnitude 1 or 2 at each odd index. Neighboring large and small jumps in this order are coprime. The cyclic pair $J_{a-1},J_0$ is not needed.

* $a=2n$, $n$ even. On even positions start with alternating $B,-B$ and on odd positions use alternating $0,1$. Add integers between $-1$ and $2$ to the even positions to make the total $h$. This is possible since the uncorrected sum is $n/2$.
* $a=2n$, $n$ odd. On even positions start with alternating $B,-B$ for $n-1$ entries, followed by zero. On odd positions alternate $0,1$ for $n-1$ entries followed by 2. Add integers from $[-2,2]$ on the even positions, making the total $h$ and the difference between the first and last even-position values odd. Indeed the needed sum is $h-(n+3)/2$, of magnitude at most $2n-3$. For even $B$ take the two endpoint corrections in $[-1,1]$ of odd sum, for odd $B$ of even sum; the remaining $n-2$ entries then allow every desired sum. The last small jump $J_{a-1}$ has magnitude two, and its only used neighbor $J_{a-2}$ is odd.
* $a=2n+1$. Take $u_0=0$. At the other $n$ even positions use alternating $B,-B$ when $n$ is even; for $n$ odd start with $B,-2B,B$ followed by alternating $-B,B$. At the $n$ odd positions alternate 0 and 1, ending in 1. Add integers from $[-1,2]$ to the $n$ noninitial even positions for total $h$, possible since the starting sum is $\lceil n/2\rceil$. The last small jump goes from 1 to $u_0=0$, and the last large jump goes from the final even position to the first odd position.

These choices meet all jump conditions by subtraction. The large base terms sum to zero and their cumulative sums have range at most $2B$, so
$$
 P\le2B+3a,\quad A\le2B+3,\quad |d_i-D|\le2B+4\le .01D,\quad A^2\le D/2.
$$
The adjacent offset bound uses that a pair contains at most one large base term, including the odd-length wrap. Also $B-4\ge .26\sqrt D$ and $3B+4\le1.06\sqrt D$.

Take the consecutive target path beginning at 4 and ending at 3, omitting only the edge $3\to4$. For edge $g\to g+1$ the common donors are $g-4,g-3,g-2$, and their two packet differences are successive jumps in the prescribed linear order. For total signed weight $C$ take a nearest integer $q$ to $C/d_{g-3}$. The residual has magnitude at most $.505D$. Write it as $Jx+J'v$, using the signed differences of the other two donors from the middle donor, with $J$ large. Choose $x$ nearest the residual divided by $J$, imposing also the correct parity if $|J'|=2$ (then $J$ is odd). Consequently
$$
 |x|\le \frac{1.01D}{2\cdot .26\sqrt D}+1,\qquad
 |v|\le |J|/2\le .53\sqrt D.
$$
Move $x,v$ on the corresponding outer donors and $q-x-v$ on the middle donor. These changes give exactly $C$.

Any entry is touched on at most two edges, and is on the middle donor of at most one, since the middle donor index increases at every edge. By (2), total possible loss at any entry divided by $m$ is therefore at most
$$
 \frac{4.5mP+4aA^2+a+6d_{\max}}{.99Dm}
       +\frac{4.95\sqrt D+4}{m}
 \le\frac{3.04+4.95z}{\sqrt D}+13.64\,\frac aD+.00023.
$$
The last estimate uses $m\ge20000a,\ a\ge6$. Initial counts divided by $m$ exceed $.249$ since $|u_i|\le2B+2$. If $r\le.15$, the loss bound is below $.066$ by $D\ge970a,\ z\le.167$. If $r>.15$ it is below $.036$ by $D\ge2780a$. In both cases every final count exceeds $\ell_g$ since
$$
 \ell_g/m\le\tau/m+2A/m\le r+.00006+\sqrt2\,z/\sqrt D<r+.0033 .
$$
Finally $\ell_g-d_i\ge a-2+y-2(2B+4)\ge4$.

## 4. Actual tangent conclusion

In both cases $M_i\ge K_g$ and $1\le d_i\le K_g-2$ by $D\ge4850,\ z\le.167$ and the offset bounds. Every positive count $p$ satisfies $p\ge\ell_g$ and
$$       p-\lceil p(d_i+1)/\ell_g\rceil\ge\ell_g-d_i-1\ge3.$$
The genuine cluster and private-middle-column tests with the cubic-root lemma therefore apply directly. All counts and weighted targets are exact, hence all receivers fill and the same minor and integer-grid conclusion follows.
