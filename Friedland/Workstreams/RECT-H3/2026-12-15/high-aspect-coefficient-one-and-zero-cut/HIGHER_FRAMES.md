# Higher-layer aggregate frames without a general own kernel

**M.** In strict rectangular H3 suppose
$$
 a\ge10^{10},\qquad 2\le Q=E/L\le a^{1/3}/100,\qquad
 \frac{a^2}{120Q}\le b\le \frac{4a^2}{5Q}.
$$
Then the genuine critical tangent map is surjective, giving the H3 integer grid. This includes arbitrary support ranks at growing $Q$ and uses neither the first-layer general-kernel hypothesis nor an exact budget.

Use $N=ab$, $D=Q-1$, $d=E-L$, $A=a-1$, $B=b-1$, $n=\dim\pi_1J_i$. With $\xi=(E+1)/(ab)<1.00001Q/a$ rounding gives $c/L>1/\xi-1$, hence $c>E$ and $p<c$. Put $H=E-p,\ u=H-m,\ C_*=c/(c-L)$. Then $C_*-1<\xi/(1-2\xi)<1.001Q/a$ and $C_*<1.00001$. The exact movement theorem gives
$$
 u<C_*D m,\qquad H<C_*Qm,\qquad s>D w/C_* .
$$
Indeed $(c-w)u\le(r-c)m-\nu-\sigma<cDm$, and the latter inequality for $s$ follows from $\nu+(r-c)p-rs+(r-w)j\le w(d-s)$ by $r-c=cD+\sigma/L$. Use fractional pure-arm interpolation with $v=E/B$, $e=\lfloor a/v\rfloor$, and $t=\lfloor ev\rfloor$. Since $t\ge a-v-1$, it gives
$$
 m-n\le\frac BL(1+1/t)(1+1.001D/a)m,\qquad n>.19\,am/L .
$$
For the strict lower bound use $v<1.000006Q$, $1/t<1.00001/a$, $Q b/a^2\le.8$, and $A=a-1$; multiplying the factors increases their sum bound by less than $.001Q/a$.

## Small frames over a non-general own kernel

Fix a label $i$ and condition on its two factors. In the two own quotient axes of sizes $A,B$, the $R=r-1=AB-d$ old projected pairs are generic. Their annihilator $K_i$ is **not** presumed a general $d$-plane. Put $X_i=\pi_1J_i$, $s_0=\min(s,\lfloor A/3\rfloor,\lfloor B/(2A)\rfloor)$ and choose a general $s_0$-plane $U\subset P_i$ via its relative Grassmann bundle. Then at every old first mark the evaluation $U\to(\mathbb C^B)^*$ has rank $s_0$. Here is the needed incidence proof.

If a kernel occurs at one old mark generically, it occurs at every one by permutation symmetry fixing $i$. Each nonzero member of $U$ is of rank $>.99 A$: a matrix of rank at most $.99 A$ through $R$ generic pairs would require its rank-locus dimension to exceed $R$, or $(A-k)(B-k)<d$, contradicting $(A-k)(B-k)\ge .01 A(B-.99 A)>d$. Choose an ordered basis map of $U$ (at most $s_0 AB$ parameters) and a projective coefficient witness in $\mathbb P^{s_0-1}$ for each old pair, to represent a nonzero member separately killing its first mark. For fixed witnesses and basis, each old first mark costs $>.99 A$ conditions. The old second marks may be free. The sum of the extra parameters, $s_0 AB+(s_0-1)R$, is strictly less than $.99 A R$, since $s_0\le A/3$ and $R>.99AB$. Thus the incidence cannot dominate the old pairs. This proves the evaluation assertion without assuming independence of $U$ from the marks.

Write $h_0=\dim\langle G^t v:G\in U,\ v\in X_i\rangle$. For fixed $X_i$, an arbitrary framed $s_0$-tuple of matrices restricts to an arbitrary $B$-by-$s_0 n$ matrix. Therefore the rank condition costs $(s_0n-h_0)(B-h_0)$ parameters, unchanged after quotienting the frames by $\mathrm{GL}_{s_0}$. Allow $n(A-n)$ parameters to choose $X_i$, and $s_0(AB-s_0)$ to choose $U$ before the rank cost. For fixed $U,X_i$, each old mark costs at least $s_0$ conditions in its second vector: on the open where the first evaluation is injective, the old second vector is in the annihilator of its $s_0$-dimensional image. Dominance thus implies
$$
 (s_0n-h_0)(B-h_0)\le s_0(d-s_0)+n(A-n).                     \tag{*}
$$
This is the higher-deficit substitute for the generic-own-kernel bound. It is obtained from actual pair equations, not an independent Grassmannian model for $K_i$.

## Large contacts excluded by the aggregate frame shadow

Suppose $m\ge .20\sqrt N/Q$. Then
$$
 n>.042\sqrt{a/Q}\ge .42 a^{1/3},\qquad n>42Q .
$$
For the first bound use $L/(a\sqrt b)<.895/\sqrt Q$. The second and third comparisons use $100Q\le a^{1/3}$. As $s_0n\le B/2$, (*) gives $h_0>.95s_0 n$ by $2d/(nB)+2A/(s_0 B)<.05$. Apply the aggregate frame-gradient proof from the first-layer paper: its only dependence on the particular $d$ was the just-proved bound on $h_0$, the number of leading variables, and the final numerical contradiction. Namely normalize a local $s$-frame of $P_i$ on the fixed-$T$ fiber whose first $s_0$ center forms span $U$. Their evaluation derivatives in first velocities spanning $X_i$ give at least $h_0$ linear leading terms. Components with at least $n/2$ such terms carry more than $.45s_0 n$ of them. Multiplying radial coordinate germs by these frame coordinates, and applying the normalized lex shadow estimate at degree $40$, gives
$$
 (.45/41) s_0 n r\le w H.
$$
The degree condition holds because $n/2>.21 a^{1/3}$ implies $\binom{\lceil n/2\rceil+40}{40}\ge (.21 a^{1/3})^{40}/40!>a^3\ge N$ at $a=10^{10}$ and thereafter. For the radial span and its upper bound use the same exact radial proof with $p<c$; no first-layer hypothesis occurs there.

But $s_0>600 w/(1.00001L)$: this follows for the first term of its minimum from $s>D w/C_*$ and $D\ge1$, and for the other two since both exceed $600$ and $w\le L$. Also $ar/L^2>1.24Q$ by $r=ab-E$ and $Q b/a^2\le.8$. Thus $H<1.00001Qm$ would force
$$
 1.00001>\frac{.45(.19)600(1.24)}{41(1.00001)}>1.5,
$$
impossible. Hence $m<.20\sqrt N/Q$.

## Long radial transfer finishes

If $u=0$, use the common tangent contradiction ($r>5L+11$). Otherwise $u+1\le2u$ and $s=d-u+j>.999d$ using the upper bound on $m$. Therefore
$$
 t_*=\lfloor (u+1)p/s\rfloor+1 < 2(1.00001)Qm/.999+1 < .402\sqrt N .
$$
Since $n>0$ and $2t_*<b$, the genuine long-selection independence and exact radial transfer of LONG_RADIAL.md yield a nonzero symmetric outside coefficient tuple of span rank $e_*\le t_*$. In sequential incidence (3) there set $R_0=r-t_*$. Its quantities satisfy $q=f_0+z\le t_*+a<.404\sqrt N$, $N-R_0+a<1.001Qb$, $k'>.99a$ and $M>.49a^2$. For the rank test again use $(a-.99a)(b-.99a)>.009N>N-R_0$. Since $\sqrt N/b\le\sqrt{120Q/a}<.001$, the left side of (3) exceeds $.48a^2b$. The right side is at most
$$
 (1.001 Q b)(.404\sqrt N)+a(.402\sqrt N)^2/4
 < a^2b\big(.405\sqrt{.8Q/a}+.402^2/4\big)<.042a^2b,
$$
a contradiction. Finally a nonzero full ordinary tangent minor has total degree at most $2abc$, and interpolation on $\{0,\ldots,2abc\}$ in each factor coordinate gives the integer-grid conclusion.

**O.** The new incidence only treats small frames, and the stated theorem uses the aspect and $Q$ bounds above. It is not a complete proof of H3; no experimental matrix rank or formal checker is invoked.
