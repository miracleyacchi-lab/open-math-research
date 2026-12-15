# Aggregate frame shadows remove the vanishing-ratio gate up to the half-square for $d\ge200$

**M.** Retain $a\ge10^6$, $a^2/120\le b\le a^2/2$. Assume
$$
 200\le d=E-L,\qquad D=d/L\le1/50.
$$
Then H3 holds. We strengthen the vertical argument in CONTACT_REFINEMENTS.md by retaining the gradients of several frame vectors. Use the movement and exact radial results already cited in the independent all-rank extension.

Throughout, $N=ab$, $A=a-1$, $B=b-1$, $n=\dim\pi_1 J_i$. A hypothetical defect would have $p<c$, $H=E-p$, $u=H-m<C_*Dm$, $C_*=c/(c-L)<1.003$, $s>D w/C_*$ as in the first-slice strip. Its refined fractional estimate gives
$$
 n\ge\frac{a-1-(1.008+1.013D)b/a}{L}\,m>.48\,a m/L ,
 \qquad H<1.021m .
$$

## Frame gradients with many independent coordinates

Put $s_0=\min(s,\lfloor B/(2A)\rfloor)$. At a fixed label choose any $s_0$ independent forms in $P_i$, spanning $P_{i,0}$, and put $X_i=\pi_1J_i$. Write
$$
 h_0=\dim\langle G^t v:G\in P_{i,0},\,v\in X_i\rangle .
$$
The output lies in the $B$-dimensional annihilator of the second mark. The genericity of $K_i$ from the fixed-first note implies
$$
 (s_0 n-h_0)(B-h_0)\le s_0(d-s_0)+n(A-n).
$$
Indeed for fixed $X_i$ an ordered $s_0$-tuple of arbitrary own-quotient matrices restricts onto an arbitrary $B$-by-$s_0n$ matrix. Charge the determinantal codimension, then change frames and count flags in the general $d$-plane as in (4) of the all-directions note. Since $h_0\le s_0n\le B/2$,
$$
 1-h_0/(s_0n)\le 2d/(nB)+2A/(s_0 B)<.05 ,
$$
using $D\le.02$, $b\ge a^2/120$, $n\ge1$.

Work on the local smooth fixed-$T$ fiber, using the pair projection chart of CONTACT_REFINEMENTS.md. Normalize the moving $s$-frame $G_1,\ldots,G_s$ of $P_i$ by constant functionals giving the identity matrix and take its first $s_0$ center values to be the chosen forms. For a functional $\chi\in P^*$ annihilating the center $P_i$, the vector germ $(\chi G_j)_{1\le j\le s}$ has zero constant term. Its first $s_0$ components have first-jet rank at least $h_0$ as $\chi$ varies: the rank is the dimension of the span modulo $P_i$ of all $\dot G_j$ for $j\le s_0$ over pair velocities. Evaluating their transposes at the first mark kills $P_i$ and gives $-G_j^t\dot x_i$ by differentiated singularity. The first velocities span $X_i$, proving the assertion.

## Vector-valued shadow count

Suppose $m\ge .14\sqrt N$. Then $n/2>.045\sqrt a$, since $L/(a\sqrt b)<.708$. Process labels in sequence as in CONTACT_SHADOW.md. Quotient the radial factor by the span of the preceding radial germs. Let $N_i$ be the dimension of the projected radial coordinate germs at this label. Their sum is $r+H$ by the radial span result for $p<c$, so $N_i\le N$.

Order first terms of vector-valued germs by increasing total degree, then component (first $s_0$ first), then a fixed monomial order. In particular the leading term of a product by a scalar germ is the product of leading terms. The vector germs from the normalized frame contain all constant coordinate vectors. By linear elimination of the first jets they also supply at least $h_0$ distinct linear leading terms in the first $s_0$ components. If component $j$ receives $d_j$ such distinct variables, then the components with $d_j\ge n/2$ receive in total more than $.45s_0 n$, by $h_0>.95s_0n$.

Products of these vector germs with the projected radial coordinate germs occur as coordinate functions of the projected tensors with the $s$ frame coefficients treated as independent vertical variables. At least $sN_i$ distinct leading terms arise from constant vectors. In each component with $d_j\ge n/2$, multiplication also by its $d_j$ selected variables increases the number in that component by at least $d_j N_i/41$. Indeed group the $N_i$ distinct scalar leading monomials by exponents in the unselected variables. For each group homogenize the selected exponents to one sufficiently large degree with a dummy variable. The shadow by the $d_j+1$ variables corresponds exactly to allowing no multiplication or one selected variable before homogenization. The normalized lex bound of CONTACT_SHADOW.md applies with degree parameter $40$, since
$$
 \binom{d_j+40}{40}\ge (.045\sqrt a)^{40}/40!>a^3\ge N .
$$
The strict estimate holds at $a=10^6$ and its ratio to $a^3$ increases thereafter. Distinct leading terms give independent coordinate functions. Summing across the disjoint components, then across labels by the successive radial quotients, proves that the fixed-$T$ tensor span $\mathcal M$ satisfies
$$
 \dim\mathcal M\ge s(r+H)+(.45/41)s_0 n(r+H).
$$
This refinement counts gradients in specific frame components, not the sum of separately estimated shadow dimensions of unrelated projections.

By the exact radial upper bound $\dim\mathcal M\le rs+pH-\dim\mathcal U_J$ we obtain $(.45/41)s_0 n r\le wH$. But $s_0>200w/(1.003L)$ since $w\le L$ and $\lfloor B/(2A)\rfloor>200$. Consequently
$$
 1.021>\frac{.45(.48)200}{41(1.003)}\frac{ar}{L^2},
$$
impossible since $ar/L^2>1.99$, using $ar/L^2\ge 2/(1+120/a)^2-240/a>1.99$ from $E<2L$. Hence $m<.14\sqrt N$.

## Small contacts

If $u=0$, all $J_i$ coincide nontrivially, excluded by COMMON_TANGENT.md as $r>5L+11$. Otherwise $u+1\le2u$, and $s\ge d-u>.998d$ as in the independent extension. The radial selection length there now satisfies
$$
 t=\lfloor(u+1)p/s\rfloor+1
 \le 2up/s+1< 2(1.003)(1.02)m/.998+1 <.289\sqrt N.
$$
Thus the same long-selection argument works with $q<.301\sqrt N$; the final numerical upper bound there becomes $2.01(.301)\sqrt{.5}+.289^2/4<.46$ in units of $a^2 b$, still below $.48$. This excludes every defect and gives the integer witness by the same genuine maximal-minor interpolation.
