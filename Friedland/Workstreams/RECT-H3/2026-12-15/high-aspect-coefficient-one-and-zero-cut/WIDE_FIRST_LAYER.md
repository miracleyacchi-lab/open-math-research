# Low-ratio first layer up to nine tenths of the square width

**M.** In strict rectangular H3, suppose
$$
 a\ge10^8,\quad a^2/120\le b\le9a^2/10,\quad
 0<d=E-L\le (2/5)L .
$$
Then the literal critical tangent map has full rank, and a nonzero full minor yields the H3 integer-grid witness. This extends beyond the half-square range. The proof uses the preceding fixed-first Grassmann test, aggregate frame-shadow lemma, genuine long radial compression, and low-$d$ junction. At $d<200$ the low-$d$ junction proof applies unchanged: inspection of its conditions shows it uses only $a\ge10^6,\ b\ge a^2/120$, not the upper bound on $b$.

Assume $d\ge200$, write $D=d/L$, $A=a-1$, $B=b-1$, $N=ab$, $f=\operatorname{rank} T(x_i,-,-)$, $y=B-f$, $n=\dim\pi_1J_i$. The estimates of the first-slice strip up to its fractional lower bound apply: they used $a\ge715$, $b\ge300a$, $0<D<1$. In particular $c>E$, $p<c$, $s>D w/C_*$, $u=H-m<C_*Dm$, $H=E-p$, $C_*=c/(c-L)<1.003$, $C_*-1\le 1.011(1+D)/a$. We also have $A/B<1.201\cdot10^{-6}$ and $L/(a\sqrt b)<.949$.

## Better rounding of the pure-arm interpolation

Set $v=E/B=1+\delta=(1+D)(1+A/B)$ and $e_0=\lfloor a/v\rfloor$. Choose $e\le e_0$ and $t=\lfloor ev\rfloor$. The fractional interpolation lemma gives
$$
 m-n\le (e/t)H
 \le \frac BL \left(1+\frac{ev-t}{t}\right)(1+1.011D/a)m .
$$

If $.02\le D\le .4$, then $.02\le\delta<.401<1/2$. If $\{e_0\delta\}\le1/2$, choose $e=e_0$. Otherwise subtract $j=\lceil(\{e_0\delta\}-1/2)/\delta\rceil\le25$ from $e_0$. The fractional part decreases to the interval $[0,1/2]$ without wrapping, and $t\ge a-40$. Substitution gives
$$
 n\ge \frac{a-1-(.502+1.013D)b/a}{L}m>.18am/L .
$$
If $y<5A$ then $m\le y+n<6a$. Otherwise the Grassmann test of the fixed-first note gives, by $L-w\le y+A$ and $d-s<C_*D(L-w)$,
$$
 n \le \frac{1.003}{.8}(1.2D+1/D)<64 .
$$
Here $A/(sy)\le.2$, and the expression is convex in $D$, so the endpoint checks suffice. Thus $m<\max(6a,356L/a)<.034\sqrt N$.

If $0<D<.02$, then $e_0\delta>1$, because it is at least $(a/(1+A/B)-(1+D))A/B>1$ using $b\le.9a^2$. Take
$$
 e=\left\lceil\frac{\lfloor e_0\delta\rfloor}{\delta}\right\rceil .
$$
Then $e_0/2\le e\le e_0$, $\{e\delta\}<\delta<.020002$, and $t\ge a/2-2$. Hence $(ev-t)/t<.041/a$, and the fractional test yields $n>.94am/L$.

## Aggregate shadow for $D<.02$

We show $m<.10\sqrt N$. Otherwise $n/2>.049\sqrt a$. Apply the frame-gradient and vector-shadow argument of the aggregate note without alteration except for this bound and the threshold on $m$. To spell out the constants, $s_0=\min(s,\lfloor B/(2A)\rfloor)$, $h_0>.95s_0n$ by the same Grassmann count since $d/B<.020001$. The shadow with degree parameter $40$ works since
$$
 (.049\sqrt a)^{40}/40!>a^3\ge N
$$
at $a=10^8$ and thereafter. It gives $(.45/41)s_0nr\le wH$. But $s_0>200w/(1.003L)$, $H<1.021m$, and $ar/L^2>1.1$ by the dimension bounds. Thus $1.021>(.45/41)(200/1.003)(.94)(1.1)>2.2$, a contradiction.

## Finish for both ratios

We have $n>0$. If $u=0$, use COMMON_TANGENT.md as in the aggregate note. Otherwise $u+1\le2u$ and $s\ge d-u>.998d$ because $m<.10\sqrt N$, $D=d/L$ and $\sqrt N/L<.0011$. Thus the exact radial selection parameter satisfies
$$
 t_*=\lfloor (u+1)p/s\rfloor+1<2(1.003)(1+D)m/.998+1<.206\sqrt N.
$$
The final strict bound uses $m<.10\sqrt N$ when $D<.02$ and $m<.034\sqrt N$ otherwise. The long-selection independence and exact radial transfer arguments apply as in the preceding notes, producing forbidden outside coefficient candidates with span rank at most $t_*$. For clarity, in sequential incidence (3) of LONG_RADIAL.md set $R=r-t_*$. Then $q=f_0+z\le t_*+a<.208\sqrt N$, $N-R+a<2.01b$, $k'>.99a$, and $M>.49a^2$. The matrix rank bound follows from $(a-.99a)(b-.99a)>.009N>N-R$. Since $\sqrt N/b\le\sqrt{120/a}<.0011$, the left side $M(b-2q)$ exceeds $.48a^2b$. But the right side is bounded by
$$
 2.01b(.208\sqrt N)+a(.206\sqrt N)^2/4<.41a^2b ,
$$
using $\sqrt b/a\le\sqrt{.9}<.949$. This contradiction proves full rank. As before, interpolate a nonzero full ordinary tangent minor of degree at most $2abc$ in each factor coordinate on $\{0,\ldots,2abc\}$.

**O.** The result does not address $D>.4$ at this aspect, much less all dimensions or all negative layers. It relies on the preceding frame-gradient proof and pinned geometric dependencies, not on finite rank experiments.
