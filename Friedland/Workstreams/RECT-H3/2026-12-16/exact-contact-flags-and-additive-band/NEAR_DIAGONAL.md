# Four consecutive owners: a uniform near-diagonal long-third theorem

**M.** Let $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$ and $t=c-L\ge1$. Write $R=\lceil abc/(L+c)\rceil$. Then the genuine critical tangent map spans dimension $abc$, and the bounded grid witness follows, whenever
$$ 2b>(at-1)(2a-4+t). $$
More generally, for the proof it is enough that $R=\lceil a(2b+t)/4\rceil$ and $b\ge3t+8$. The latter criterion also applies to many cases outside the first sufficient inequality. There is no parity, fixed-$a$, or fixed-$t$ assumption. In particular all fixed long-axis gaps are covered beyond an explicit width, with all gap and width parities. We are not asserting an unrestricted theorem for growing gaps.

## Inputs and rounding

Use the genuine singleton specialization and determinant-coefficient split of SPLIT_GLOBAL.md in Friedland/Workstreams/RECT-H3/2026-12-16/affine-fiber-and-split-global-ranks at d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69. In that manuscript use $A=a,B=b,C=c$. The local original and augmented single-donor tests are G49A and G51A/D, with G52A at the narrow boundary: they apply for $M>K$ and $M\ge K+d-1$, where $M$ is the sending owner's size, $K$ is the receiving quotient dimension and $d$ is the leftover derivative count. The $M=K,d=1$ square test is not assumed here. Known divisible-$a$ cases may use G49B; the argument below also handles them.

We have
$$ \frac{abc}{L+c}=\frac{a(2b+t)}4-\frac{at(2a-4+t)}{4(2b+2a-4+t)}. $$
The first width inequality makes the final term strictly smaller than $1/4$, so rounding gives the second rank criterion. For $a\ge4,t\ge2$ the inequality also gives $b\ge3t+8$ by substitution ($2b>(4t-1)(4+t)$). For $t=1$ it gives $b\ge8$; the proof below in this case only needs $b\ge8$.

Set
$$ m=\lfloor(2b+t)/4\rfloor,\quad y=2b+t-4m\in\{0,1,2,3\},\quad
h=\lceil ay/4\rceil,\quad D=2m-b=(t-y)/2. $$
Then $R=am+h$, $0\le h<a$. We have $D\ge-1$; equality is precisely $t=1,b$ odd. Throughout, the low and high counts are $m$ and $m+1$, and every quotient has dimension at least three. The stated width bounds imply $D+2\le b-m-2$ when $D\ge0$: equivalently $b\ge3D+8$, which follows from $D\le t/2$ and from $D=0$ if $t=1,b$ even.

## Nonnegative D

Index owners cyclically modulo $a$, with
$$ u_i=\lfloor(i+1)h/a\rfloor-\lfloor ih/a\rfloor,\qquad M_i=m+u_i,\qquad K_i=b-M_i. $$
The sum of the bits on every four consecutive positions is at least $\lfloor4h/a\rfloor\ge y$. Give each source $i$ the single full receiver $i+1$; the leftover derivative dimension is $d_i=D+u_i+u_{i+1}\ge0$. The single partial destination is $g=i+3$, distinct both from the owner and from its full receiver even at $a=4$.

At this target set $u=u_{i+2},v=u_{i+3}$ and $k=b-m=m-D$. The remaining third length is $c-2m-u-v=D+y+a-2-u-v$ and the ordinary exterior-label count is $R-2m-u-v$. Thus the needed derivative count is the positive part of
$$
x=(k-v)(D+y+a-2-u-v)-(R-2m-u-v)
=m(D+y-u-v)-(D+v)(D+y+a-2-u-v)-h+u+v .
$$
If $D\ge1$ the subtracted product is at least $2$, so $x\le m(D+y-u-v)\le m d_i$ by the four-position inequality. For $D=0$, if $v=1$ the product is at least one and $h\ge1$; if $v=0$, $h\ge u$. This gives the same bound. Since $d_i\le K_g-1$, this demand is within the true capacity $M_i d_i$.

Every exterior source has $M\ge K_g$, and
$$ M_i-K_g=D+u_i+v\ge d_i-1. $$
Thus the cited local ranks apply if $M_i>K_g$. When $M_i=K_g$ and $d_i>0$ one must have $D=u_i=v=0$, $u_{i+1}=1$, and $d_i=1$. Here $y-u\le1$ and $x=m(y-u)-h+u$. If $y-u\le0$ no derivative is needed. If $y-u=1$ then $h\ge u+1$ since $a\ge4$, and $x\le m-1$. Route $m-1$ labels to $g$ and one to waste, using the repeated-color split in SPLIT_GLOBAL.md, not any odd square single-donor formula. This proves the nonnegative case with actual rows.

## Negative D: the odd middle axis, first gap

Here $b=2m+1$, $t=1$, $c=2m+a$, $h=\lceil3a/4\rceil$, and $l=a-h=\lfloor a/4\rfloor\ge1$. Order the owners cyclically in $l$ groups
$$ L_i,H_{i,1},H_{i,2},H_{i,3},\ \text{possibly further high owners,} $$
where each $L$ is low and each $H$ high; distribute all leftover highs arbitrarily. Every full edge goes to the next owner. Then $d=1$ on high-to-high edges and zero otherwise. The positive demand at each target is computed exactly as in the previous section:
* at each $L_i$ it is $m+l$;
* at each $H_{i,1}$ it is $\max(0,m-h+1)$;
* at all other highs it is zero, since their raw demand is $2-h\le0$.

Use $H_{i,1}$ to send $m$ labels to $L_{i+1}$ and one to waste. Use $H_{i,2}$ to send $l$ to $L_{i+1}$, $\max(0,m-h+1)$ to $H_{i,1}$ and the rest to waste. This is possible even without $m\ge h-1$, since $l\le m-1$ by $a\le b=2m+1$ and $m\ge4$. In all cases there are at least two waste labels in the second list: either $h-l\ge2$ or $m+1-l\ge2$. Both lists obey the repeated-color rule, and no destination is its own sender or that sender's full receiver. The case $l=1$ simply wraps back to the same group's low owner.

Only one extension of the ordinary-completion rule is required. At a high target every exterior owner has $M\ge K=m$. At a low target $g$ the active partial donors and their full receivers are all high, hence have $M=m+1=K_g$. Other low owners have $M=m<K_g$. These low owners are **ordinary only**, and their quotient maps are not used by either active donor in the nonzero assigned minor for this target. Therefore leave those other low quotient maps and bases free while testing this target. For fixed surjective $P_g$, any generic list of $m$ projected middle vectors is obtained from $m$ independent vectors of the middle space: lift the list and define the other owner's kernel to be their span, then choose a surjective quotient with this kernel. The third labels also project freely because these owners are not among the removed ones. Thus their ordinary decomposable rows impose one condition each until full rank, by the same irreducibility argument as in §6 of SPLIT_GLOBAL.md. This is an open condition in the original parameters. The finitely many other conditions, including full normalizations and tests at other targets, are met simultaneously by intersecting nonempty opens, not by pretending those low maps stay free after every test is fixed.

Finally the split determinant coefficient and the lifts through the actual two perturbations in SPLIT_GLOBAL.md give the required tangent rank. The genuine full minor has total degree at most $2abc$, so coordinatewise interpolation gives the prescribed integer-grid witness. There is no finite extrapolation or assumption about the rank of an abstract tangent model.
