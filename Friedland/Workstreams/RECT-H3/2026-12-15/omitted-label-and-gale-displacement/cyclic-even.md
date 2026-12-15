# Cyclic two-plane transfer with arbitrary numbers of full and partial recipients

**Theorem.** For $a=2s\ge6$, $a\le b<c<(a-1)(b-1)$, $L=a+b-2$ and $r=\lceil abc/(L+c)\rceil$, assume $c>L$ and $s\mid r$. Then rectangular H3 holds. No aspect, defect, or further divisibility hypothesis is used. This extends the even-four two-plane degeneration, whose first-order actual row identity, quotient lemma, monic marker identity and polynomial-bin interpolation are used here.

Put
$$
 m=r/s,\quad D=m-b,\quad k=2b-m,\quad \ell=c-m .
$$
Then $b<m<2b$, $\ell>0$, $sm>c$, and
$$
 m[D+2(s-1)]-k\ell=m(L+c)-2bc\ge0 .
$$
Use $s$ two-planes in the first factor indexed cyclically, with $m$ labels in each. At order zero the conormal on target plane $g$ is a map $F_g$ from the third factor modulo that plane's own third factors (dimension $\ell$) to $K_g$ of dimension $k$, the annihilator of the plane's own radial pairs. Its quotient map from the plane tensored with $B$ onto $K_g^*$ is generic by the companion pencil argument, independently for distinct planes. Labels from any other source impose the two ordinary A-arm rows at their own third vector projected to this quotient of the third factor. For $k\le2$ these two rows generically kill every such evaluation and the other $(s-1)m\ge\ell$ labels suffice. Assume $k\ge3$.

## 1. Cumulative transfer from a source

Set
$$
 w=\min(s-1,\lfloor D/(k-2)\rfloor),\qquad f=w(k-2).
$$
Give source $h$ the next $w$ planes as full recipients. When $w<s-1$, set $R=D-f<k-2$ and designate plane $h+w+1$ as the partial recipient (including if $R=0$). Use the actual first-factor perturbation from the even proof, now with component $t_i^2 e_1$ toward each full recipient, plus $\epsilon$ times a separately chosen perturbation toward the partial recipient. Here $i$ runs over the $m$ labels of $h$ and $e_1$ denotes the first basis vector of each target plane. As before $W=\ker Y$ has dimension $D$ for the source middle matrix $Y$.

For a fixed label, the ordinary two A-arm rows on each target restrict its value to dimension $k-2$. On these restricted values the $D$ derivative rows have a combined matrix with $f$ full-recipient columns and, if present, $k-2$ partial-recipient columns multiplied by $\epsilon$. The entries are from the true divided differences; completing the missing diagonal term uses the A-arms. In particular the completed map for a full recipient is
$$
 W\to K_g^*,\qquad
 v\longmapsto P_{g,1}Y\,\mathrm{diag}(t)\,v,
$$
read modulo the two ordinary rows $P_{g,1}y_i,P_{g,2}y_i$. Here $P_{g,1},P_{g,2}$ are the two component quotient maps. The full-recipient columns together have rank $f$ generically.

For clarity, verify this simultaneously at all labels of one source. Use the monic moment-marker construction of the even paper with $D$ markers, each preceded by at least one retained exponent, and a nonempty initial block. This fits because $b-D=k\ge3$. In the extraction basis of $W$, the vectors $Y\,\mathrm{diag}(t)v$ are the distinct coordinate vectors immediately preceding the markers. Each $y_i$ has initial coordinate one. Assign $k-2$ distinct markers to each full recipient. In that recipient quotient send those predecessor vectors under $P_{g,1}$ to the first $k-2$ coordinate vectors, all other predecessor vectors to zero, and the initial constant coordinate under $P_{g,1}$ and $P_{g,2}$ to the last two coordinate vectors, all unspecified values zero. Modulo the ordinary rows the assigned vectors are independent. This also realizes exactly the span of unassigned markers as the common left kernel of the full columns. These are allowable specialization tests on free quotient matrices: any nonzero minor persists on the dense open of genuine quotient realizations. The argument for each source is on the common parameter space with all its own and recipient labels variable, so the full-rank opens intersect.

At every source label, project the derivative equations to the left kernel of these full columns and divide the projected equations by $\epsilon$. Keep also $f$ independent full-column rows. In the limit $\epsilon\to0$, all evaluations on the full recipients must vanish, and the partial recipient is tested by the remaining projected derivative rows plus its ordinary rows. This argument is a rank test on the already imposed ordinary A-arm kernel: locally choose bases by nonzero minors, equivalently append the ordinary rows and eliminate their pivots. It does not assert that independent values at the several labels could be prescribed by a form. The full-column identities force vanishing at each label and require no such independence.

## 2. One target after the full transfers

For a fixed target $g$, the $wm$ full-source third factors kill it if $wm\ge\ell$. This includes $w=s-1$. Otherwise factor out their span, leaving length
$$
 \ell'=\ell-wm>0 .
$$
The partial source is $h=g-w-1$ and its own full recipients are precisely the already used full sources for $g$. These planes are distinct from $h,g$. Hence the quotient specializations of §1 at $h$ are independent of the quotient on $g$. Their third vectors, used solely to take the quotient of the third factor here, can be chosen independently.

We claim the $m(R+2)$ tests of the partial source on $F_g$ attain rank
$$
 \min\{m(R+2),k\ell'\}.
$$
For $\ell'\ge m$, take independent projected third vectors; one needs only $R+2\le k$ independent rows at each label. Use $t^2 e_1$ in the partial component as well and the same predecessor construction, assigning all $R$ remaining markers to distinct directions separate from the two ordinary ones. For $\ell'<m$, apply the even proof's polynomial bins with $R+2$ bins, $k$ columns of length $\ell'$ and $m$ available indices. Here are the details allowing the extra full-recipient markers.

* If $m(R+2)\ge k\ell'$, use the balanced or cut bins of that proof. If $m(R+2)< k\ell'$, fill exactly $R+2$ complete bins of length $m$ from the start of the layout and leave the remaining columns and possible partial column as a tail. With $m=q\ell'+v$ use the same polynomial matrix with leading cyclic shift $v$ (for $v=0$ use independent width-$q$ bins). The endpoint argument shows any kernel vector is determined by the tail, supported only in the remaining number of coordinates on its first partially covered column when applicable. Thus the kernel dimension is at most $k\ell'-m(R+2)$, proving full row rank.
* Reserve two nonempty bins for the ordinary rows; use the others for active derivative markers, largest width first. When an empty derivative bin occurs, give it a block of length one rather than zero, as explained below. Append the $f$ full-recipient markers last, each with a block of length one. The available retained positions before these appended blocks are $b-f=k+R$. With all bins nonempty the original bound on total incidences $k+R+1$ gives initial block length at least the larger reserved width. With empty derivative bins the sharper bound $k+N-1$, where $N$ is the number of nonempty bins, yields the same estimate after spending one position per empty bin. In a two-bin layout ($R=0$), simply use ordinary rows from the initial block; no power construction is required on the partial component. For $R>0$, balanced bins can be chosen positive since $k\ge R+2$; a nonbalanced layout has at least three nonempty bins by the same arithmetic as before.
* For the active markers take the single-power partial perturbation and the ordered scales of the even proof. The appended markers and unused blocks at the end have no influence on earlier moments. The specializations of the full-recipient quotients give precisely the active and unused markers as the left kernel, so the active projected rows are those same polynomial rows. The two ordinary rows come from the initial block. The remaining $s-w-2$ groups have not been used in this target test.

## 3. The extra paired rows

Let $N=(s-w-2)m$. After the partial test the residual dimension is at most $2N$, by the initial slack identity and the subtraction of $wm(k-2)$ from the derivative budget together with the full-source ordinary tests. For $N=0$ we are done. Otherwise the $N$ remaining labels supply pairs of ordinary rows with freely variable middle and projected third vectors. We prove that they kill this residual subspace of maps.

We may work with generic source, target and extra parameters. The pencil $P_1+tP_2$ on the target (including the value at infinity) is surjective everywhere for a generic pair when $k<b$: the companion pencil has this property and the bad incidence projects from a projective line, hence is closed. For any $\lceil k/2\rceil$ labels among the partial and extra groups, their ordinary row pairs span $K_g^*$ generically: use independent middle vectors for these labels and then arbitrary images under the two quotient maps. The finitely many such opens intersect with the preceding rank conditions. The extra labels are not involved in any of the earlier specializations for this target.

If the current space of maps has some evaluation image of dimension at least two, a generic pair kills two dimensions. Indeed, on any two-dimensional subspace of that image the two induced linear maps from $B$ to its dual are each surjective and every nonzero combination is surjective. They therefore cannot have dependent outputs at every $y$: a surjective linear map and a second pointwise proportional linear map are proportional, by testing two independent outputs and their sum and then the kernel. A generic third vector gives the same rank conclusion by openness. If only one dimension remains, one pair suffices.

Otherwise, if at least two dimensions remain but every evaluation image has dimension at most one, every map has image in a common line $\mathbb C\theta$. Indeed a map of rank at least two would force every other map pointwise proportional to it to be a scalar multiple by the same argument. Two rank-one maps with distinct image lines would give independent outputs at a common generic input. Thus all remaining maps are $\theta\otimes f$. After $j$ extra labels, among the $m+j$ partial and processed extra labels at most $u=\lfloor(k-1)/2\rfloor$ can have both ordinary rows zero on $\theta$. Their third vectors are in general linear position, so the remaining dimension is at most $\max(0,\ell'-(m+j-u))$. Each subsequent generic pair removes at least one dimension until zero. This suffices since
$$
 m+N-\ell'=sm-c\ge u.
$$
Indeed $w\le s-3$ gives $D<(s-2)(k-2)$, hence $b<(s-1)k-2(s-2)$, so $sk-L>k-2$. Since $c\le mL/k$ and $m\ge k$, we have $sm-c\ge (m/k)(sk-L)\ge u$. These successive generic choices can equivalently be taken over independent indeterminates, preserving all finite generic position requirements.

This proves full rank at the limiting projected system for each target on a nonempty open. The target tests are on the same unrestricted middle/third factors and perturbation parameters. The full-recipient perturbations remain $t_i^2 e_1$ throughout; for partial perturbations allow arbitrary vectors, so their individual specializations need not coincide. Intersect the opens. Passing back first from the projected $\epsilon$ limit, then from the genuine first-order kernel test, gives the desired full tangent rank. The ordinary maximal-minor grid bridge applies. This is not a claim for arbitrary remainders $r\bmod s$ or for odd $a$.
