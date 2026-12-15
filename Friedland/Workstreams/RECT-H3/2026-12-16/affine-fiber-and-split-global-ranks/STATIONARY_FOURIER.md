# Balanced cyclic transport for pure second arms

**M.** Let $V,W$ have dimensions $a,b$ and take $r$ general marked pairs $x_i,y_i$ over $\mathbb C$. Put $E=ab-r$, $\mathcal R=\sum_i\mathbb C x_i\otimes y_i$, and $U_i=(x_i\otimes W+\mathcal R)/\mathcal R$. For $1\le e\le b$, $1\le t=qe+s\le r$, $q\ge1$, $0\le s<e$, suppose
$$
       tb\le eE,\qquad  a\ge 2q+3.
$$
Then the $t$ selected genuine pure second arms, with general $e$-dimensional codes, sum directly modulo the genuine radials: the rank of $\sum_{i\le t}z_i\otimes U_i$ is $t(b-1)$. There is no restriction on $s$ relative to $a$ and no divisibility of $b$ by $e$. For $e<b$ and $qe\le b$, the dimension assumption can instead be $a\ge q+3$.

The old integral-part pencil in the G63 packet only needed $t(b-1)\le eE$ but had restrictions on $s$ and $t$. We do not claim its slightly weaker budget here. When $s=0$, take groups of $q$ with each code a coordinate vector. In each group the $q$ first factors are independent and the $r-q$ remaining radials are independent after projecting away those first factors since $r-q\le(a-q)b$. The finitely many corresponding nonempty opens intersect. Assume $0<s<e$.

## Actual selected labels and column quotients

Index second coordinates by $j\in\mathbb Z/b$ and use auxiliary basis $E_i$, $i\in\mathbb Z/e$. Take primitive roots $\xi,\zeta$ of orders $e,b$. Set $v_i=\xi^i$, $\varphi_k=\sum_i v_i^k E_i$ and
$$
 I=\{\lfloor le/s\rfloor:0\le l<s\},\qquad
 d=\lfloor b(e-s)/e\rfloor,\qquad
 D=\{\lfloor lb/d\rfloor:0\le l<d\}.
$$
The main group has $e$ base labels with codes $E_i$ and $s$ extra labels with codes $\varphi_k$, $k\in I$. Each of $q-1$ ordinary groups has $e$ labels with the $e$ distinct basis codes. Give each label a coordinate second mark, injectively **within each of these $q+1$ lists**. Thus there can be one owner from each list in any given column.

In the first space use two three-dimensional spaces with conic vectors $B(t)=(1,t,t^2)$ and $A(t)=(1,t,t^2)$ respectively, identifying the line by $B(0)=A(1)$ so the total dimension is five. Put base first marks at $B(v_i)$ and extra first marks at $A(w_k)$ for distinct $w_k\notin\{0,1\}$. Write $w=A(\infty)=(0,0,1)$ on the extra conic. Each ordinary group uses its own disjoint two-dimensional summand, with distinct projective marks within the group. This uses $5+2(q-1)$ dimensions.

In column $j$ map the first space onto $q+1$ coordinates: the main coordinate, the last coordinate, and one for each ordinary group. Let $u_j=u\zeta^j$ with a general nonzero $u$. Denote the base and extra owners' parameters there by $\lambda_j,\eta_j$ respectively; when absent take dummies not on the corresponding list and avoid $\lambda_j=0,\eta_j=1$. In the main and last coordinates use
$$
 B(t)\longmapsto(t-\lambda_j)(1-u_jt,1),\qquad
 A(t)\longmapsto(t-\eta_j)(1,t).
$$
Multiply the second formula by a nonzero column scalar to agree on the identified vector. These are linear maps of the conic coordinates, together surjective onto the two coordinates, and $w$ goes to a nonzero multiple of the last coordinate. Each ordinary plane maps to its corresponding coordinate by a nonzero functional killing the owner if present and no other marks. Extend by zero on unused dimensions. All owners are independent in the kernel: neither individual conic mark lies on the common line and the ordinary marks are from different summands. Fill the kernel to a basis of $a-q-1$ vectors, using the owners themselves. Pair them with this column's second mark as the baseline radials.

In this quotient by baseline radials every retained pure arm in column $j$ has the indicated code and indicated image of its first mark up to nonzero scalars. To prove independence, **adjoin virtual columns only for the test**: for each omitted owner in its own column put back the direction from the corresponding formula without the vanishing scalar factor. Ordinary lists then fill their independent summands. The $e$ base labels pivot independently in the main coordinate; the extra labels' residual span in the last coordinate is
$$
 C_j=\left\langle (1-u_j T)^{-1}\varphi_k-w_k\varphi_k : k\in I\right\rangle,
 \qquad T\varphi_k=\varphi_{k+1}.
$$
Indeed $T$ is diagonal in the $E_i$ basis with entries $v_i$, so this is literal elimination of the main coordinate. No virtual direction will count as an actual arm.

## The two cyclic words

Add $d$ true radials $w\otimes(\zeta^{ij})_{j\in\mathbb Z/b}$ for $i\in D$. We prove that all their auxiliary copies and the enlarged arm list just described are independent. In a relation, divide each column by its nonzero scalar image of $w$, absorbing the scalar in the free arm coefficients. Thus the last-coordinate sequence $v(j)=\sum_{i\in D}\zeta^{ij}a_i$ with auxiliary vectors $a_i$ must belong to $C_j$. For row $k\in\mathbb Z/e$ write $v_k$ for its $\varphi_k$ coefficient as a sequence in $j$, put $U=\operatorname{diag}(u_j)$, and use unknown sequences $z_k$ supported on $k\in I$. Exactly the equations for that representation are
$$
 h_k=U h_{k-1}+z_k,\qquad v_k=h_k-w_k z_k
$$
where the last term is zero outside $I$. This follows by taking $h(j)=(1-u_j T)^{-1}z(j)$. Fourier expand the sequences in the basis $\zeta^{ij}$. Multiplication by $U$ sends frequency $i-1$ to $i$ with factor $u$. Each $v_k$ is supported in $D$. Thus on every finite cycle $(k,i)\mapsto(k+1,i+1)$ in $\mathbb Z/e\times\mathbb Z/b$ the following rules hold, with $h_-$ the preceding scalar and $h$ the present one.

* If $k\notin I$, then $h=u h_-$. If also $i\notin D$, necessarily $h=h_-=0$ (a sink).
* If $k\in I$, $i\notin D$, then $(1-w_k)h+w_k u h_-=0$, again invertible propagation.
* If $k\in I$, $i\in D$, there can be a new free $h$ (a source).

In any $N$ consecutive positions, counting periodically, the difference of source and sink counts is
$$
  \#I+\#D-N\le\lceil Ns/e\rceil+\lceil Nd/b\rceil-N\le1.
$$
Here the counts on the left are visits in those positions, and the bound for each list follows directly by counting integers $l$ in a half-open interval after scaling the defining floor formula. The last inequality uses $s/e+d/b\le1$. Hence between consecutive sources, even across a cycle boundary, there is a sink. Invertible propagation on the intervening nonspecial positions forces every value to vanish. A cycle without a source also vanishes: either there is a sink or its propagation multiplier is a nonzero constant times $u$ to the cycle length, different from one for general $u$. Consequently $h,z,v$ and all $a_i$ are zero. This also proves the extra labels were independent, not merely that their span missed the added radials.

The total number of true radials is $(a-q-1)b+d=ab-\lceil tb/e\rceil\ge r$. Remove virtual directions and delete any excess nonselected radials, retaining all selected marks. Linear independence of the surviving copies and the actual arm directions modulo their own lines persists. This supplies a nonzero minor on the original parameters; passing to general marks is valid.

## Smaller first space for short code batches

Suppose $e<b$ and $qe\le b$. Choose the base owners at $j=0,\ldots,e-1$ with $\lambda_j=\xi^j$. The values $u_j/\lambda_j$ at these columns are pairwise distinct: their phases after removing $u$ are $j(1/b-1/e)$ modulo one if compatible exponential roots are used, and these have total range less than one. Choose a **common** nonzero dummy $\lambda_*$ for all remaining columns avoiding the base parameters and keeping all the $u_j/\lambda_j$ distinct, possible since the $\zeta^j$ are distinct and only finitely many choices are forbidden. Now put $\eta_j=u_j/(u_j-\lambda_j)$ and choose the $s$ extra marks $w_k$ precisely as the values $\eta_j$ on $s$ distinct columns among the first $e$. They are all distinct and nonzero, different from one. In addition to $B(0)=A(1)$ identify $B(\infty)=A(0)$. Indeed the ratios of the two column images in the identified coordinates agree since $u_j/\lambda_j=-\eta_j/(1-\eta_j)$. Thus the main space has dimension four. Its owner marks are independent: neither lies in the common two-plane (on each conic this plane contains exactly the two identified parameters). The propagation argument is unchanged: $w_k/(w_k-1)=u_j/\lambda_j$ for a fixed assigned $j$, so each corresponding multiplier has an additional power of $u$. No cycle without sources or sinks therefore has multiplier identically one.

Place the $(q-1)e$ ordinary labels in pairwise different columns **outside** the first $e$, possible by the new size hypothesis. Use $q-1$ additional independent vectors $d_1,\ldots,d_{q-1}$ and set $d_0=B(\lambda_*)$ inside the main space. This vector is independent of $w=A(\infty)$. Put distinct marks $d_h+\alpha_i d_0$ in ordinary group $h$.

* At columns without ordinary owners, map the main space by the given two coordinates and $d_h$ to ordinary coordinate $h$. Each ordinary list may leak into the two main coordinates but pivots independently by its own basis codes. All other marks and $w$ have no ordinary coordinate.
* At an ordinary owner column in group $h$ with parameter $\alpha_*$, the two main coordinates already kill $d_0$ by the dummy choice. Add a linear functional of the main space into ordinary coordinate $h$, sending $d_0$ to one and $w$ to zero. Send $d_h$ to $-\alpha_*$ times that coordinate and the other $d_l$ to coordinate $l$. The ordinary owner is killed, its list retains nonzero multiples of its own coordinate at all nonowners, and the virtual missing direction can be that coordinate. Other ordinary groups leak only into coordinate $h$. These enlarged ordinary lists span their entire coordinate summands and have zero main coordinates. Projecting them away therefore leaves precisely the earlier two-coordinate construction, with no change to the images of $w$.

All quotient maps are onto with independent owners in their kernels. This proves the small-first-space assertion.

## Every first-stationary relation is excluded on the long third axis

**M.** In strict H3 with $c>L$, the projection of the full true tangent-relation space onto the tuple of first projective velocities is injective. There is no hypothesis on the Gale support, the intersection dimension or the aspect ratio.

Put $q=\lfloor E/b\rfloor$. Here $q\ge1$ since $E=\lfloor abL/(L+c)\rfloor\ge L$, $r>ab/2>E$ since $c>L$, $q<a/2$, and $0\le\sigma<L+c<2r$. A third-coordinate batch of width $e$ has capacity $\lfloor eE/b\rfloor$ whenever the lemma applies with this many labels. Its integral part is exactly $q$, and its size is at most $E<r$. Smaller loads simply retain a subset of these arm conditions without deleting any radials. If the capacities add to at least $r$, assign all $r$ labels among the batches. For each batch a minor is nonzero as a polynomial in its codes and the common pairs, so all finitely many opens intersect. Take the codes supported in the corresponding distinct direct summands of the third space. The full pure second map in the radial quotient is then injective for those codes, hence for general ones. A relation with stationary first projective velocities has zero second projective velocities; the remaining third velocities vanish by independence of the radials. Here the two projective charts and affine third axis remove the trivial within-label scaling relations.

It remains to verify the capacity sum. If $a\ge2q+3$, take as many width-$b$ batches as possible, followed by one nonzero remainder if needed. The total capacity is $\lfloor cE/b\rfloor\ge r$ since $(a-2)r\ge2r>\sigma$.

If $q\ge2$, the weaker first-space bound $a\ge q+3$ always holds. Use $k=\lceil c/e_0\rceil$ batches of widths at most $e_0=\lfloor b/q\rfloor$. Since the sum of floors is an integer strictly larger than $cE/b-k$, it suffices to have
$$
   \frac{cE}{b}-r=\frac{(a-2)r-\sigma}{b}\ \ge k-1.
$$
As $b/q>2$, $e_0>2b/(3q)$, and $L+c\le ab/q$ gives $c<(a/q-1)b$. Thus $k-1<c/e_0<3(a-q)/2$. For $a\ge7$ the left side is larger than $a(a-4)/2\ge3(a-q)/2$. For $a=5,6$ one has $q=2$ and $\sigma<L+c\le ab/2$, so the left side exceeds $a(a-3)/2\ge3(a-q)/2$.

Only $a=4$, $q=1$ remains. Use $e_0=b-1$, permitted by the short-batch lemma. Since $b+3\le c\le3b-4$, the batch count $k$ is two or three. Write $S=2r-\sigma=4bc-r(b+c)$, so that $S>8bc/(b+c+2)-(b+c)$. When $c\le2b-2$, this gives $S>b$ by $8bc-(2b+c)(b+c+2)>0$, a concave quadratic positive at $b+3$ and $2b-2$ whenever this interval is nonempty. Thus $S/b\ge k-1$.

When $c\ge2b-1$, put $y=3b-c\in[4,b+1]$ and $D_0=3b-r=\lfloor b(y+6)/(4b-y+2)\rfloor$. We need $S\ge2b$, or $(4b-y)D_0\ge b(y+2)$. For $y\ge11$, dropping less than one in the floor suffices because
$$
 2b(y-6)-y^2+2y\ge y^2-12y+12>0
$$
by $b\ge y-1$. For the remaining values use the following lower bounds on $D_0$. The middle column holds throughout by $D_0\ge\lfloor(y+6)/4\rfloor$ and implies the claim outside the indicated exceptions. On the indicated intervals the last bound follows by multiplying by $4b-y+2$, and implies the claim there as well. These are symbolic inequalities for all widths.

| $y$ | lower bound | exception interval | strengthened bound |
|---|---:|---|---:|
|4|2|none| |
|5|2|$4\le b\le9$|3|
|6|3|none| |
|7|3|$b=6$|4|
|8|3|$7\le b\le11$|4|
|9|3|$8\le b\le26$|4|
|10|4|$b=9$|5|

This exhausts the long-third formats.

## Contact consequence and scope

By the contact-lift identity all true left relations have projected pair components in the actual $J_i$. A defect implies a nonzero such relation, so the first projection dimension $n_1$ of $J_i$ is positive for every label by generic symmetry. Moreover $\nu+\sigma\le r n_1$. For $a\ge2q+3$, applying the width-$b$ lemma with $t=E$ gives the exact unrounded estimate
$$
                    H\ge(E/b)(m-n_1).
$$
Indeed the $E$ selected pure second pieces of $J_i$ have dimension $m-n_1$ and lie in $S$ after radial projection, so their coded direct sum lies in the auxiliary space tensored with $S$. No independence of arbitrary contact planes is presumed.

This excludes the first-stationary branch for every support rank, not mixed relations or general H3. The older G62 pure-second routing statement and G63 integral-part pencil are background comparisons; this proof of arm independence does not assume either rank claim. The application to $J_i$ uses the earlier contact lifts in 2026-12-15/uniform-high-rank-contact/LIFTS.md.
