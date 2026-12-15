# Optional sharpening of the bounded finite box

Use the notation and numbered formulas of Projection rigidity. For $k\ge64$ we in fact have $b<3k$. Consequently the bounded box shrinks to
$$
 k\le435,\quad a\le436,\quad b\le911,\quad c\le1213.
$$
No enumeration or proof inside this box is claimed.

Suppose $B\ge3,\ k\ge64$. The derivation from (6) still applies since $2B-3-3/k>0$. It gives
$$
 D<1/7,\qquad A_0<3/8,\qquad U<7/40
$$
by (4), since $7/40-(7/40)^2/2>1/7+1/64$. Now $J/(bk^2)\le (1+(11/8)(65/64)/3)/64<3/128$. Write $z=1/B\in[0,1/3]$. From (2),
$$
 \delta/(bk^2)\ \ge\ \frac{(1+A_0)B}{1+A_0+2B}
 =\frac B{1+2B}+\frac{2B^2 A_0}{(1+2B)(1+A_0+2B)}
 \ge\frac37+\frac{18 A_0}{7(7+3/8)}.
$$
From (5) and $d\ge(1/2-D)k^2$,
$$
 \delta/(bk^2)
 \le \frac{3}{128}+(F+1/k)\big[1+(A_0-5/14)z\big]
 -(F-U)\big[F(1-Fz)+(1-F)A_0z\big].
$$
The coefficient of $A_0$ is at most $(65/64)/3<18/[7(7+3/8)]$. Subtract this common linear comparison and replace $U$ by $7/40$ in the remaining upper bound. The necessary inequality is
$$
 3/7 \le 5/128+F(1-5z/14)-(F-7/40)F(1-Fz).
$$
The right side is affine in $z$. At $z=0$ it is at most $5/128+(1+7/40)^2/4<3/7$. At $z=1/3$ use the upper bound
$$
 5/128+F(1-5/42+7/40)-(2/3+7/120)F^2
 \le 5/128+\frac{(1-5/42+7/40)^2}{4(2/3+7/120)} <3/7.
$$
Here we used $F^3\le F^2$ and kept the coefficient of $U$ in the quadratic, so no sign assumption on $F-7/40$ is needed. This proves $b<3k$.

Recall that $a\le436,b\le1739$ from the preceding box. For $a\ge306$, if $E\ge g(128)$, the largest $t\le a-1$ with $g(t)\le E$ is at least $128$. Equality at $a-1$ or
$E-g(t)\le L-2t-1\le 436+1739-2-257<2048$
then gives H3 by G9/G12/G14/G17. Consequently any remaining bounded defect has $ab/2<128(a+b-129)$ since $\lfloor ab/2\rfloor\le E<g(128)$. This says $(a-256)(b-256)<32512$. With $x=a-256\in[50,180]$, it gives $b<256+32512/50<907$ and $a+b<512+x+32512/x\le512+50+32512/50<1213$, since $180^2<32512$. If instead $a\le305$, the cutoffs $b<9k$ for $k<64$ and $b<3k$ otherwise give $b\le911$ and $c\le305+911-3=1213$, as claimed.
