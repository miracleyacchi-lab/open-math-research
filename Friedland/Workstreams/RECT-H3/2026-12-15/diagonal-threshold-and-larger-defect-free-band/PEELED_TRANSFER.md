# Peeling the negative group itself: a global transfer for a wider non-equality region

Use the notation of the previous transfer papers. Let $t=s+1$, $s\ge6$, $f(s)<E<f(t)$, $J=tL-E$, $\delta=f(t)-E\ge1$, $W=s(s-1)$, $H=J-W=2s+\delta$. Suppose
\[
 L=qJ+R,\quad q\ge1,\quad 0<R<J,\quad J,R\ \text{even},
 \qquad J-R\le qW .
\]
Then the full original H3 assertion holds, with no restriction on the rounding surplus. This includes the case $q\ge2$, $J\le2W$ with **every** positive even remainder. We use genuine negative-group transfer with a repeated first-order weight; the ordinary crosses in its repeated block are retained for other receivers.

## Allocation

Put $u=tc-r=(cJ-\sigma)/L$, $v=c-u$. Thus $u\le cJ/L<c$ and $u>(J-3)/2$ since $c>b\ge L/2$ and $\sigma<L+c$. Assign $u$ low groups of size $s$ and $v$ high groups of size $t$ on the $c$ third-axis slices, hence exactly $r$ labels. Of the $u$ receivers, give $\lceil uR/J\rceil$ of them $q$ private high groups each, and the others $q-1$ each. The total assigned high groups is $\lceil uL/J\rceil-u\le v$.

Each high group supplies $H$ first-order conditions to its assigned receiver, with a further packet of $W$ ordinary crosses still available. All low groups also supply a $W$ packet. For a receiver with $l\in\{q-1,q\}$ assigned groups the remaining demand is
\[
 P=\kappa_s-lH=L-(l+1)H .
\]
It is even. The smaller demand is $(q+1)W-(J-R)\ge W$ and the larger demand is $qW+R$. Put $B=\lceil R/W\rceil$, so $W\le P\le(q+B)W$. The total demand is at most $cW$: indeed
\[
 u(L-H)-\bigl(\lceil uL/J\rceil-u\bigr)H
 \le uL(1-H/J)=uLW/J\le cW.
\]
Place the even demands end-to-end and tile by intervals of length $W$, ignoring excess supply. Since every demand is at least $W$, each sending template meets at most two receivers; each receiver meets at most $q+B+1$ sending templates. No low group may send to itself. Each of the $c$ templates excludes at most two actual sources, while any actual low source is excluded by at most $q+B+1$ templates and any high source by none. As $c>b\ge(qJ+R)/2$, $J\ge44$ and $B\le R/W+1$, we have $c\ge q+B+3$. Hall's theorem assigns distinct actual sources to all templates: a subset of at most $c-2$ templates has at least $c-2$ permitted sources and larger subsets allow all sources collectively. A high group is allowed to send some or all of its ordinary packet to its own assigned low receiver.

## Actual factors

For an assigned high group, fix $s$ of its $t$ labels as a repeated set. In addition to its own third basis vector, the remaining label receives $\epsilon$ times its assigned target vector, and all repeated labels receive zero at this order. The first-order image of the group's kernel is its weighted sum with weight one at the exceptional label and zero on the repeated set. Its rank before quotienting by the target is $H$: it is the intersection of the exceptional $H_i$ (dimension $L$) with the sum of the repeated $H_j$ (dimension $f(s)$), their joint sum being all of $V$. In particular the $W=s(s-1)$ ordinary crosses within the repeated set have zero first-order image and remain available. For unassigned high groups omit the first-order movement; still select $s$ labels for the auxiliary packet.

On every repeated set and on each low group, order the $s$ labels by $p=0,\ldots,s-1$. The $2p$ directed crosses joining $p$ to lower indices constitute its ordinary packet. Any even two-way split of $W$ is realized by assigning each such packet to one of the two targets, using the subset sums of $1,\ldots,s-1$. Add $\epsilon^2\eta^{s-p}$ times the assigned target vector to label $p$. For $p>p'$ the crossed difference at these labels cancels at both zeroth and first orders. Dividing by $\epsilon^2\eta^{s-p}$ gives the requested cross at its target, plus a term vanishing at $\eta=0$. On the high-group kernel use the ordinary first-order division by $\epsilon$; the added terms vanish at $\epsilon=0$. Thus all used columns are regularized combinations of real tangent arms, not independent fictitious evaluation coefficients. An unused end of a packet may be directed arbitrarily and its columns ignored.

## Local verification of the rank

Fix one receiver. Write $l$ for its assigned high groups, $P$ for the number of incoming ordinary directed crosses. Let $U$ count labels incident to the received ordinary crosses outside the assigned groups. Thus $U\le(q+B+1)s\le(q+2)s+R/(s-1)$. Put
\[
 N=r-s-lt-U,\qquad C=2sl+P.
\]
Inside each assigned high group the forced first-order crosses are precisely the $2s$ directed edges between the exceptional label and the repeated ones. All auxiliary edges from that group are within its repeated set, so none is counted twice.

These rectangle entries, along with the fixed radial diagonals, are independent after both target projections. In fact $2t\le a+1$ by the adjacent proof. If $a\ge3s+2$, all sending sizes are at most $t\le(a-s)/2$ and their sum is at most $qt+(q+2)s+R/(s-1)\le2(b-s)$ by $2b\ge qJ+R+2$ and $J\ge s(s+1)+2$. The sum-of-squares test of the single-negative proof applies. Otherwise $b\ge qJ+R-3s+1\ge qt+(q+3)s+R/(s-1)$: for $q\ge2$ use $q(J-2s-1)\ge6s-1$, and for $q=1$ use $R\ge J-W=2s+\delta$. Thus the projected second vectors are jointly independent. This verifies the needed independence also for selected sublists of entries.

The dual lifts are exactly as before: $F\in K_S$, and each assigned group has a unique $G_i\in W_{\rm dual}$ with $G_i-d_jF\in K_{\{j\}}$, where $d_j$ is zero on the repeated labels and one on the exceptional label. Here $W_{\rm dual}$ denotes the common annihilator of the radial pairs, to avoid confusion with the integer $W$. The lifts impose precisely the indicated $2s$ crosses on $F$, and the auxiliary assigned equations impose the further $P$. If $G_i$ is proportional to $F$, then $F$ kills at least one donor label separately as well as all $s$ target labels, hence $F=0$ since $\kappa_t<0$. Thus the previous nonproportionality argument still applies despite the repeated weights. Before the $N$ exterior tests the available dimensions are exactly $N+\kappa_s-C$ for $F$ and at most $[N-\delta]_+$ per $G_i$; the assignment gives $\kappa_s-C=l\delta$. If $l=0$ the exterior scalar tests alone suffice.

We check the estimates needed to reuse the multi-negative and varying-ratio incidence. We have $a\ge2t-1\ge13$, $J\ge t(t-1)+2\ge44$, $q\le 2b/J$, $b\ge J/2$, and
\[
 N\ge r-(2q+3)t-R/(s-1)>ab/3-70b/44\ge \max(4a-6,2b+2).
\]
Here $(2q+3)t+R/(s-1)\le(qJ+R)\max(5t/J,1/(s-1))\le 70b/44$, and for the final comparison $b\ge22$, $a\ge13$. Thus $N\ge\kappa_s-C+2$. If $2t\le a$, then $f(2t)-E=t(L-3t+1)+\delta\ge L+2$ since $L\ge t(t-1)+2$ and $t\ge7$; if $2t>a$ the union of two donors kills the whole homogeneous difference. These are exactly the two proper-span estimates (3).

Finally, in the varying-ratio case of the unbounded proof the desired nonnegative difference, for $2\le h\le l$, is
\[
 N-\kappa_s+C+(h-2)\delta-h(2(a-t)-1)-(b-2t)
 \ge r-2qa-a-2b+t-R/(s-1)>0 .
\]
Indeed $N\ge r-(2q+3)t-R/(s-1)$, $\kappa_s-C\le\kappa_s=a+b-2t-\delta$ and $h\le q$. For the last strict inequality use $r>a(b+1)/3$, $q\le2b/J$, $b\ge J/2$ to bound it below by $ab(1/3-16/(3J))-12b/5+t>0$. The constant-ratio case is excluded by (3) exactly as in the unbounded proof, and the independent exterior evaluations give relative projective dimension $\kappa_s-C-l\delta-1=-1$. The weighted-code argument is unchanged: it uses only the homogeneous spaces of the $G_i$, the nonproportionality, the indicated counts and symmetry of the exterior labels, all verified here. Therefore every receiver is full.

All local opens coexist on the same pair parameter space. The divided columns above at zero give full rank; a nonzero full minor persists for nonzero parameters. Grid interpolation yields the required integral factors. No arbitrary-H3 conclusion beyond the stated hypotheses is asserted.


## An explicit infinite family beyond the two previous carry bounds

For every odd \(t\ge7\), set \(a=3t+1,\ L=6t^2+2,\ b=L+2-a,\ c=2L,\ J=t^2-1,\ R=8,\ q=6\), and let \(s=t-1\). Then \(ab=3(tL-J)\), so \(r=2(tL-J)\) exactly and \(E=tL-J\). The format is strict: \(a\le b<c\), and \(2L<3t(b-1)=(a-1)(b-1)\) for \(t\ge7\). Also \(f(t)-E=t-1\) and \(f(t)-f(s)=L-2t+2>t-1\). Thus this is a genuine non-equality layer.
The peeled condition holds since \(J-R=t^2-9\le6(t-1)(t-2)\), and \(J,R\) are even. The older cyclic carry condition \(g\ge J-W\) fails: \(g=\gcd(L,J)=8\) but \(J-W=3t-3>8\). The simple uniform allocation also fails: \(u=tc-r=2J\), \(v=c-u=2(L-J)\), and \(\lceil (L-J)/J\rceil=6\), so \(v<6u\). This statement concerns these two routing rules only and does not assert the triples were inaccessible to all prior methods.
