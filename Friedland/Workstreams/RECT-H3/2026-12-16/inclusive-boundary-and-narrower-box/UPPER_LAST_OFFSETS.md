# The two boundary offsets by a genuine return transfer

**M.** Continue the Gale-valued scalar transfer notation, setting $q=a-2\ge3$, $h=E-L$, and suppose
$$ b=(q+1)h+t,\qquad t\in\{0,1\},\qquad h\ge(q+1)^2. $$
Then the full critical tangent rank and bounded integer-grid conclusion hold. This includes the entire critical plateau, not only the top value of $c$. No independent rank test is assumed at a shared receiver.

The only new issue compared with the upper-strip manuscript is that some $K_j=h$ must occur, so the putative singleton derivative count $K_j-h-1$ would be negative. Instead of using such a count, we produce a free scalar per label, send actual first-coordinate values to the high receivers, and return the residual through one of them. The return has to contend with an actual shared Gale block.

## 1. Top of the plateau and common quotients

Use
$$
 H=qh-q+1,\qquad c_*=R-H=qb-1+t.
$$
Indeed $R=(q+2)qh-q$ for $t=0$, and $R=(q+2)qh+1$ for $t=1$. The quantity $EH-Rh$ is $2h-q(q-1)$ or $h-(q^2-1)$ respectively, in $[0,E)$. Thus $H=\lceil Rh/E\rceil$. Since the original critical ceiling gives $E(R-c)\ge Rh$, we have $c\le c_*$. Prove full span at $c_*$ with $R$ labels; projection of the third space gives full span for $c$, by the literal tangent-arm formulas (or generic projection of the rank-open set).

Use owners and targets indexed by $0,\ldots,a-1$. For $t=0$ the two low indices are $0,1$; for $t=1$ only $0$ is low. All others are high. Give lows $K_j=h$ and highs $K_j=h+1$; these sum to $E$. Exchange $0,1$ by the nominal destination permutation, and cycle the $q$ other high indices $2,\ldots,a-1$. Call these $q$ targets the receivers. In both cases each low target has $M=qh$ source labels, $M-H=q-1$. Each receiver has
$$ M_R=qh-1+t,\quad \ell_R=M_R-H=q-2+t,\quad
 D=M_R-(h+1)\ell_R=(2-t)h-q+1. $$
For $t=1$ there is also the high target 1 of the low source, with $M=qh+1,\ M-H=q$.

Modify the pencil from §1 of the upper-strip manuscript. Each high tail is $\mathbf C^h$, each low tail is the same hyperplane omitting its last coordinate. Take the pencil plus all these tails subject to their sum being zero in $\mathbf C^h$. The dimension is again $b$; each projection uses its own pencil functional and tail. For any source, the free normalized middle bases have first coordinate 1 at every nonown target (with the fixed rescalings as before), its own tail zero and all other tails summing to zero. Original dual first coordinates must be restored by nonzero constants, which can be absorbed into velocities or the chosen transfer weights.

For a **high nominal target**, the first row and all other tails at the full targets give a basis of the label row space ($W=0$). Its own nominal tail matrix $B$ is arbitrary generic: every coordinate has at least one available full high target, even when $q=3$. Make the prescribed sums $-B$ with free contrasts as in the upper-strip proof; for the last coordinate only high full targets enter. The local nominal variables are precisely $x_u=(-B_u\cdot x'_u,x'_u)$ with arbitrary $x'_u\in\mathbf C^h$. For a **low nominal target**, all $q$ full targets are high. The full tail rows and first row now have exactly one relation, the sum in the last coordinate. The nominal low tail is arbitrary generic in its $h-1$ coordinates, set by the other row sums. The $q$ last-coordinate rows may be arbitrary with sum zero and independent modulo that relation and the other rows, by basis extension. These are open conditions. There is no negative-dimensional kernel.

For all nominal charts use the compatibility test (1) of the upper-strip paper, at $H=R-c_*$, with independent $H$ by $M$ blocks $\Gamma$ of rank $H$ and columns $\gamma_u$. Call the nominal compatibility map $C$. For any of these ordinary-only charts, with $K$ coordinates and $\ell=M-H>0$, its kernel is described by the $M$ ordinary tests on $K\ell$ unknowns using third marks from the kernel of $\Gamma$. The attainable generic rank of those tests is $\min(M,K\ell)$: affine-normalized middle columns $(1,B_u)$ and arbitrary third marks give generic decomposable tests up to nonzero rescaling. The resulting nominal cokernel has dimension $[M-K\ell]_+$, and the nominal kernel $[K\ell-M]_+$. In particular:
* Each low has injective $C$ and cokernel dimension $h$.
* Each receiver has injective $C$ and cokernel dimension $D$.
* The extra high target 1 for $t=1$ has kernel dimension $q-1$ and zero cokernel.

For each low or receiver, **any one fixed nonzero line** in its output coordinate space tensored with $\mathbf C^H$ maps onto its nominal cokernel. Indeed, projection of the ordinary local hyperplane to the coordinate space modulo that line is generically onto at every label, and the Gale block is onto. This claim only needs finitely many lines.

## 2. Actual delivery from the low charts, and the one extra high chart

At a low target set its source's nominal velocity zero and all full velocities proportional to the label slope $t_u$ as in (2) of the upper-strip paper. Choose the last tail rows at full targets to be $\eta^{-1}b_f$ with $\sum_f b_f=0$. Use velocity multipliers $\eta^{-1}/\mu_f$, with nonzero freely chosen $\mu_f$. The one relation of the full stack gives a free scalar $s_u$ for every label, independent of its low ordinary hyperplane variable. The full output tail at $f$ has only the last coordinate $\eta\mu_f s_u$; its first entry is $-\mu_f b_f(u)s_u$. This follows directly from (2), including the ordinary completions. At the limit each receiver sees a pure first-line Gale input
$$
 G_f(s)=\sum_{\text{low charts }i} \Gamma_i
               \operatorname{diag}(\mu_{if} b_{if})s_i
 \quad\text{in }\mathbf C^H, \tag{4}
$$
where signs and the fixed pencil-coordinate conversions are absorbed in the weights. The combined scalar domain has dimension $N=(2-t)qh$. The nominal low maps remain injective.

The stack of any $u$ of these $q$ inputs has generic rank $\min(N,uH)$. To see this, for each low chart the per-label coefficient vector across receivers is arbitrary in a hyperplane of $\mathbf C^q$ with all defining entries nonzero. For two charts take distinct such hyperplanes, by the independent velocity multipliers. Projection to any proper subset of $u$ receivers is onto. Hence the columns there are generic decomposable vectors in $\mathbf C^H\otimes\mathbf C^u$ and have the claimed rank. For all receivers simultaneously, the columns of one chart span generically up to $(q-1)H$, more than or equal to $qh$ under the hypothesis. In the two-chart case their available subspaces sum to the whole $qH$-space and $2qh\le qH$. The independent-representatives argument of the upper-strip paper applies: first choose independent columns in the prescribed linear spaces; as decomposables span each, multilinearity of a nonzero minor permits decomposable columns. This proves the stack ranks. All necessary $b$-row and Gale-block generic conditions hold by intersection in their common irreducible parameter space. There is no assumption of independent per-target Gale labels.

If $t=1$, send the $q-1$ deficient nominal dimensions of target 1 to one receiver, not the return receiver chosen below. This is precisely assertion 3 and the single-target case of §3 of the upper-strip proof, with $n=1$, $K=h+1$, $M=qh+1$, $\ell=q$. The exponent cost is $\le h+6\le M$ and $q-1\le H$. All its full targets are high. Its incoming line there is surjective on the receiver cokernel as just proved, and its own disjoint Gale block can rotate the $(q-1)$-space arbitrarily. Thus we may reserve any chosen $(q-1)$-plane of that receiver's cokernel for this contribution and first test (4) modulo the reserved plane, choosing the high chart rotation last. Its own target 1 does not receive a low scalar. No other nominal high target sends anything except for the return described next.

## 3. One receiver returns to a low target

Choose any one of the $q$ receivers as the return receiver, and use a fixed first tail direction at target 0 (not the omitted last one). From the return receiver's source use the single-sink construction of §3 of the upper-strip paper, with $W=0$. It only needs one common special coordinate among its full targets, which this direction supplies. For the omitted last tail coordinate at low full targets simply allocate the row sum among the high full targets; at least one exists. As in that construction, use $w_*\in\ker\mathbf1$ with $B w_*$ a nonzero coordinate vector along the chosen direction, and the nominal velocity $v_u$. The nominal physical scaling of one tail coordinate leaves the incoming **first-only** line (4) unchanged. The return into the low tail is precisely $\sum_u \gamma_u l_u w_*$ on the nominal variables. Other receivers without outgoing terms may take their nominal velocity zero.

Here we prove the needed joint rank of the return, not merely its individual rank. In unscaled nominal coordinates let $P:\mathbf C^H\to Q$ be the first-line map onto the return receiver's cokernel, $\dim Q=D$. For a first-line input in $\ker P$, its nominal solution is unique. Let $L':\ker P\to\mathbf C^H$ be the associated output scalar sequence after its Gale summation, ignoring harmless nonzero overall weights. We claim
$$                \operatorname{rank}(P L')\ge\min(h,D). \tag{5} $$
Write $Z$ for the $M_R$ by $\ell_R$ kernel basis of the receiver's $\Gamma$, with rows $z_u^\mathsf T$. The compatibility of its tails means $x'_u=Xz_u$ for an arbitrary $h$ by $\ell_R$ matrix $X$. Thus $\ker P$ consists of the vectors
$$        \Gamma\big( B_u\cdot Xz_u\big)_u; $$
the parametrization is injective by nominal injectivity. By (2) its return is, up to a fixed sign,
$$
 \Gamma\left( \sum_{k\ne u} w_{*,k}
       \frac{v_k-v_u}{t_k-t_u}\,(B_k-B_u)\cdot X z_u \right)_u.
$$
To test modulo $\ker P$ one therefore works modulo the column span of $Z$ and of the $h\ell_R$ products of the tail rows with the columns of $Z$.

Make $\ell_R$ groups of labels, using a distinct standard basis mark $z$ in each group. All groups but the first have size $h+1$, and the first has size $h+1+D$. In each group choose $h$ support labels with $B_u$ the coordinate basis, all other $B_u=0$. This has nominal injectivity. In the first group take nonzero weights summing to zero on its $h$ support labels, zero elsewhere; these are $w_*$. Put $v=1$ on this support and 0 elsewhere. In the first group, modulo ordinary products and constants, compare its $D$ extra labels to one nonsupport reference label $u_0$. The displayed output on the first column of $X$ has entries
$$
    w_{*,k}\left((t_k-t_u)^{-1}-(t_k-t_{u_0})^{-1}\right).
$$
It is a row- and column-scaled Cauchy matrix of rank $\min(h,D)$ for distinct slopes. This proves (5), including $\ell_R=1$. Also $B w_*\ne0$; an invertible change of tail coordinates makes it the required first tail direction, leaving the product span and the rank calculation unchanged. We may perturb to any additional rank opens before the physical basis extension.

## 4. Paying the residual without assuming independence at the return

The total number of scalar dimensions left beyond the receiver budgets, after reserving the extra high contribution where present, is
$$
 J=N-qD+t(q-1)=
 \begin{cases}q(q-1)&t=0,\\ q^2-1&t=1.\end{cases}
$$
The assumed threshold gives $h,D\ge J$, $H\ge D+2J$, and $D\ge q-1$. The nominal cokernel at target 0 has dimension $h$. Denote the surjective incoming line map there by $A:\mathbf C^H\to\mathbf C^h$. It may depend on the very Gale block used in (4); we do **not** rotate it separately.

At each nonreturn receiver prescribe $D$ row conditions, or $D-(q-1)$ at the receiver with the reservation. At the return receiver provisionally prescribe $D+J$ rows. These numbers sum to $N$ and each is at most $H$. By the stack ranks of (4), the independent-representatives argument applied to the row spaces of the $G_f$ gives independent rows in all these numbers. For nonreturn receivers their prescribed rows are realizable by rotating each receiver's own Gale block: a first-line cokernel map is surjective, also after the reserved quotient. Hence the remaining scalar kernel has dimension $D+J$ and is mapped injectively by the full $G_f$ at the return receiver onto a subspace $S\subset\mathbf C^H$ of that dimension. The provisional rows at the return receiver were used only to certify this injectivity.

Rotating the return receiver's Gale block amounts to choosing an arbitrary $g\in\mathrm{GL}(H)$ so its first test is $P g$ on $S$, and on the part passing this test the returned output at target 0 is $A g^{-1} L' g$. These are coupled by the same $g$. By (5) choose a $J$-plane $V\subset\ker P$ with $P L'$ injective on it. There is a $(D+J)$-plane $S'$ with
$$
              S'\cap\ker P=V,\qquad S'\cap L'(V)=0.
$$
Indeed choose a section of $P$ on $P L'(V)$ by adding to its lifts in $L'(V)$ a $J$-dimensional set of independent vectors in $\ker P$ modulo $V$; this is possible since $\dim\ker P=H-D\ge2J$. Extend the section to the rest of $Q$ and adjoin $V$ to its image. Now choose a $J$-plane disjoint from $S$ on which $A$ is injective; both are nonempty open conditions since $H\ge D+2J$ and $h\ge J$. Map $S$ to $S'$ and that disjoint plane to $L'(V)$ by a common isomorphism $g$, extending bases. Thus the first test leaves exactly the inverse image of $V$, and the actual return is injective there. This proves all low scalar variables zero. The reserved contribution, if any, is then injective as planned, and all remaining nominal variables vanish.

All local charts and velocity choices are actual ones of the same fixed pencil; there is no new independent middle quotient on the returning edge. At nonzero scaling parameters the variables may be changed by invertible maps as in the upper-strip proof; in particular low free scalars parameterize their exact one-dimensional full relations. The limiting compatibility matrix is injective, so minors give injectivity before the scalings and then full rank before the original radial limit. Projection to $c$ and the same polynomial integer-grid argument conclude the theorem.
