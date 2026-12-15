## Addendum: the first gap by controlled four-label collisions

**M.** For $c=L+1$, $a\ge200000$ and $b\ge100000(a+1)$, H3 holds. With the preceding two sector arguments this covers **all** $t=c-L\ge1$ under $a\ge200000,\ b\ge100000(a+t)$. We use the same genuine singleton model, and the canonical positive theorem at 2026-12-15/all-canonical-positive-budgets/PROOF.md, pinned as in §1. The normal first-gap four-consecutive-owners test can be used whenever $R=\lceil a(2b+1)/4\rceil$, so only failures of that rounding identity need consideration.

### Arithmetic localization

Write $E=ab-R$, $f(n)=n(L-n+1)$, and choose the canonical $n$ as in the positive theorem. Unless already covered we have
$$ nL<E<f(n+1),\qquad E=\lfloor abL/(2L+1)\rfloor.$$
Set $x=a-2n$ and $e=a(2b+1)-4R$. A failure of the rounding identity gives the positive integer $e$. Directly
$$ xb>n(2a-3),\qquad (x-2)b<(n+1)(a+x-3-n/L),\qquad
0<e\le\frac{a(2a-3)}{2b+2a-3}<x. $$
The first two follow by substituting the floor expression, noting that $f(n+1)$ is integral, and the last strict inequality follows from the first. Also $x$ and $e$ have the same parity. From $f(n+1)>E$ we get $n+1>ab/(2b+2a-3)>.4999a$. Thus $x<.001a$ and $n(n+1)<L$ gives $b>.24a^2$. If $x\ge5$ the second displayed bound would give $b<.18a^2$, impossible. Consequently $x=e+2$ with $e=1$ or $2$. In particular
$$ .24a^2<b<\frac{(a-e)(a+e-1)}{2e}<\frac{a^2}{2e}. \tag{7} $$

Let $m=\lfloor b/2\rfloor$ and use $h=R-am$ high owners of size $m+1$, the rest low of size $m$. Here $m\ge.124a^2$, using $xb>n(2a-3)$ with $x\le4$ and $n\ge(a-4)/2$. Each full edge is to the next owner as in §1. We use three kinds of targets, with different nonvanishing tests in the same common parameter family.

### Collision mechanism and the three tests

Keep only derivative donors with leftover count $d=1$ (all others below have $d=0$). Some of their labels are divided into disjoint classes of **four**. In such a class make the full slope exactly equal on all four labels. Different classes have distinct slopes, different also from every regular label. At a collided evaluation $i$ the full components from all outside-class differences, together with the ordinary row at $i$, span $M-3=K_f-2$ dimensions at the full receiver $f$, since $K_f=M-1$ and the corresponding $M-3$ projected columns are generically independent. This sacrifices precisely two dimensions at each of the four labels, hence eight per class, relative to a full receiver. At each regular evaluation all the full components still span $K_f$, because every slope difference from this evaluation is nonzero. Their normalization kernel still uses the original $W$.

Assign each four-class to a single uncovered low target $g$, different from its own source and full receiver. In the partial perturbation use only the component at $g$ on this class, with four distinct coefficients $\epsilon v_i$. Every within-class difference has zero full component. After division by the partial parameter and by $\epsilon$, these give at every class label its three other projected middle vectors in $g$, tensored with its third mark. Together with the ordinary row these form the literal four-by-four rectangle, gaining **twelve** derivatives per class. For regular labels use the separate slope clusters of §1, with limiting slopes disjoint from the collided slopes and with all partial coefficients of order $\epsilon$. Every cross-group contribution at a regular normalized evaluation still vanishes. No normalization ever divides by zero within a collided class: there we kept the original differences. As before take the actual tangent limit first, then the partial limit, then $\epsilon$ to zero.

* At a **sacrificed** full target let $x_g$ be the previous raw partial demand (ordinary rows subtracted) and $q_h$ the number of four-classes owned by its predecessor. Require $x_g+8q_h\le0$. We use no incoming partial derivatives here. Own and full predecessor third marks are independent together, since $\ell_g=c-M_g-M_{g-1}>0$. Thus the full image lost exactly the eight dimensions per class computed above. In the quotient by that actual image and by the own rows, every other ordinary projected pair is free, since this single-target test can first fix $P_g$, the predecessor data and these two sets of third marks, then choose all other raw middle bases and third vectors freely. Generic decomposable vectors fill any such quotient up to the available row count. The displayed inequality supplies the count. This also applies when $q_h=0$ and $x_g\le0$.
* At each **uncovered** low target the incoming full edge has no collisions. Its $q_*$ four-classes supply $12q_*$ extra rows. We impose $12q_*\ge x_g$ and $4q_*\le K_g$. All their $4q_*$ projected middle vectors can be taken independent at this target, and within each class the four projected third vectors are independent since $\ell_g\ge4$. Hence their $16q_*$ rectangle rows together are independent. All other ordinary exterior columns and third marks can be chosen freely, as the original bases need only extend these lists on a nonempty open. Thus this target is filled. No regular partial group is assigned here.
* At the **matched** targets the incoming full edge likewise has no collisions. Use only regular $d=1$ groups for partial derivatives, with at least $3\ell_g$ labels per nonempty group as in §§1–3. Collided labels sent elsewhere count at this target only as ordinary exterior labels. For the local test one may specialize $W$ supported on the assigned regular group, since full-rank conditions for other targets are imposed on separate opens. In the odd-$b$ case only high-to-high edges send such derivatives, so use the disjoint-path version of §2 explained in the small-gap addendum, allowing ordinary low groups with $M<K_g$.

These tests prove nonempty opens on one common irreducible family, respecting the specified equalities of slopes. The nonzero tests for normalizations at regular evaluations and the full partial ranks at collided evaluations also meet that family generically, as the regular versus collided labels are fixed. Hence all three types are simultaneous. It remains to check the actual integer counts.

### Even middle width

If $b=2m$, $a=4h+e$. Place the $h$ highs cyclically separated by at least three lows, distributing the $e$ extra lows arbitrarily. The full edges into a high or out of one have $d=1$; other edges have zero. Raw partial demands are
$$ x_{L\leftarrow L}=m-h,\qquad x_{L\leftarrow H}=1-h,\qquad x_{H\leftarrow L}=3-a-h. $$
The $2h+e$ low-after-low targets consist of $e$ uncovered and $2h$ matched targets. All others are of the first (sacrificed) type. Use
$$ q_*=\lceil(m-h)/12\rceil,\qquad Q_*=e q_* $$
four-classes in total. Spread the $Q_*$ classes equally to within one over the $h$ low-to-high senders and send exactly $q_*$ to each uncovered target. A possible conflict is that a low-to-high sender might itself be an uncovered target. Avoid it simply by choosing the $e$ uncovered targets among the second lows after highs, never the last low before a high; there are at least $h\ge e$ such choices.

By (7), $Q_*\le .021a^2$, $4q_*<m=K_g$, and $8\lceil Q_*/h\rceil<.69a<a+h-3$. In particular the classes fit within their real senders and the full targets can pay for them. The $2h$ regular donors have $2hm+h-4Q_*$ labels left. Subtracting the matched demand $2h(m-h)$ leaves
$$ 2h^2+h-4Q_*>0 $$
since $h\ge .249a$. This proves the total cut at the matched targets.

### Odd middle width

If $b=2m+1$, let $l=a-h=(a+e)/4$, so $h=3l-e$. Isolate the $l$ lows by at least two highs each. Only the $2l-e$ high-to-high edges have $d=1$, and all other full edges have zero. The raw demands are
$$ x_{L\leftarrow H}=m+l,\qquad x_{H\leftarrow L}=m-h+1,\qquad x_{H\leftarrow H}=2-h. $$
Choose $e$ low targets uncovered, all other lows and all highs following lows matched, and the highs following highs sacrificed. Put
$$ q_*=\lceil(m+l)/12\rceil,\qquad Q_*=e q_* . $$
Distribute the classes equally to within one over the $2l-e$ high-to-high senders. No sender or its full destination is an uncovered low. Using (7), $Q_*\le .021a^2$, $4q_*<m+1=K_g$, and $8\lceil Q_* /(2l-e)\rceil<.35a<h-2$. The remaining regular supply minus the matched demand is
$$ (2l-e)(m+1)-4Q_* - (l-e)(m+l)-l(m-h+1)=2l^2+l-e-4Q_*>0. $$

### Matched transportation and conclusion

In both cases there are $N\ge.49a$ regular donors and exactly $N$ matched targets. Divide the nonnegative excess established above equally to within one over the matched demands. The resulting column counts lie between $m-a$ and $m+3a$ (the excess is at most $a^2$). The modified donor counts lie between $m-a$ and $m+1$. Use the circular argument in §6 with these row and column counts, excluding each donor and its full receiver. Its provisional-position matching works even if the donor order is changed: the difference of any actual starting point from its evenly spaced start is at most $4Q_*+N<m$. Indeed the counts before the four-class removals differ from $m$ by zero or one, and the removals total $4Q_*$, so the difference from the prorated sum on any prefix is between $-4Q_*-N$ and $4Q_*+N$. The remaining bounds follow from (7). All positive edge sizes are at least $\lfloor m/8192\rfloor\ge3(a+1)$ since $m\ge.124a^2$ and $a\ge200000$. This dominates $3\ell_g$. Each regular label gives one derivative, so this is the required matched allocation. The three genuine tests and the final integer-grid passage therefore prove H3.
