# Superquadratic widths in the first negative layer

**M.** In strict H3 suppose
$$
 a\ge10^{15},\qquad a^2\le b\le a^3/10^6,\qquad
 4/a\le D=(E-L)/L\le a^2/(8b).
$$
Then the actual ordinary tangent sum at the critical rank is full, giving the original integer-grid witness. Thus the admitted ratio $b/a^2$ is unbounded. The proof uses the general own-kernel bound (valid in this first layer), aggregate frame shadow, and the genuine long radial transfer.

Suppose a generic defect and use $A=a-1$, $B=b-1$, $N=ab$, $d=E-L$, $n=\dim\pi_1J_i$. Since $D\le.125$, rounding gives $c>E$, so $p<c$. As in the preceding first-layer proofs,
$$
 H=m+u=E-p,\quad u<C_*D m,\quad s>D w/C_*,\quad
 C_*=c/(c-L)<1.001,\quad C_*-1<1.001(1+D)/a.
$$

## Fractional fit without the near-unit rounding loss

Set $v=E/B=1+\delta$, $e_0=\lfloor a/v\rfloor$. We have $D<\delta\le1.28125D$ by $A/B\le a/b\le D/4$ and $1+D\le1.125$. In particular $v<1.161$ and $e_0\delta>1$ by $D\ge4/a$. Choose
$$
 e=\left\lceil\frac{\lfloor e_0\delta\rfloor}{\delta}\right\rceil,\qquad
 t=\lfloor ev\rfloor .
$$
Then $e_0/2\le e\le e_0$, $\{ev\}<\delta$, and $t\ge a/2-2$. Fractional pure-arm interpolation gives
$$
 m-n\le (e/t)H \le \frac BL(1+2.001\delta/a)(1+1.001D/a)m .
$$
It follows that $n\ge(a-1-3.57 D b/a)m/L>.55 am/L$ by $D b/a^2\le1/8$.

## Large contacts excluded by a growing shadow degree

If $m\ge .10\sqrt N$, then $n/2>.0274\sqrt{a^3/b}>25$. Use the general own-kernel aggregate bound with $s_0=\min(s,\lfloor B/(2A)\rfloor)$: $d<L-2$, so $K_i$ is a general $d$-plane as proved in the fixed-first note. This gives $h_0>.95 s_0n$ from the incidence determinant bound since $2d/(nB)+2A/(s_0B)<.05$. In the normalized frame proof use degree parameter $z=\lceil a^{1/4}\rceil$. Then $\binom{\lceil n/2\rceil+z}{z}\ge z^{25}/25!\ge a^{25/4}/25!>a^4\ge N$ at the stated threshold and thereafter. The aggregate frame argument yields
$$
 (.45/(z+1))s_0 n r\le wH .
$$
But $s_0>10(z+1)(b/a^2)(w/L)$. For the $s$ entry use $s>D w/C_*\ge4w/(a C_*)$ and $10(z+1) C_*<4a$; for the other entry use $\lfloor B/(2A)\rfloor>10(z+1)b/a^2$. Thus $ar/L^2>.999 a^2/b$, $H<1.126m$, and $n>.55 am/L$ contradict $1.126>.45(10)(.55)(.999)>2.4$.

## Small contacts

If $u=0$ the common tangent theorem applies ($r>5L+11$). Otherwise $u+1\le2u$ and $s\ge d-u>.999d$ since $m<.10\sqrt N$. Then
$$
 t_*=\lfloor(u+1)p/s\rfloor+1 <2(1.001)(1.125)m/.999+1 <.226\sqrt N .
$$
Since $n>0$, the genuine long-selection and exact radial arguments produce symmetric outside coefficients of span rank at most $t_*$. In sequential incidence (3) of LONG_RADIAL set $R_0=r-t_*$. Then $q=f_0+z\le t_*+a<.227\sqrt N$, $N-R_0+a<1.14b$, $k'>.99a$ and $M>.49a^2$. As $b\ge a^2$, the left side exceeds $.48a^2b$, whereas the right side divided by $a^2b$ is at most
$$
 1.14(.227)\sqrt{b/a^3}+.226^2/4<.014 .
$$
This contradiction proves full ordinary tangent rank. The standard full minor degree bound $2abc$ and interpolation on $\{0,\ldots,2abc\}$ give the exact H3 witness.

For example take $a\to\infty$ through multiples of $32{,}000{,}000$, $b=a^3/(2\cdot10^6)$ and $c=(a-1)L-a^3/16$. Then $c$ is strictly admissible eventually and $D\sim125000/a$, meeting both ratio bounds. The canonical $t=1$ satisfies $L<E<f(2)$ and $E>L$, so this is negative. In this family $b/a^2\to\infty$ and $ac/b^2\to0$. The family is outside the prior moderate-aspect first-layer bounds and the long-axis aspect gates; no claim to exhaust every historical construction.
