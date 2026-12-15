# First-layer all-rank strip via generic own kernels

**M.** Suppose $a\ge500$, $300a\le b\le(21/50)a^2$, $L/2\le d=E-L\le L-3$. Then every hypothetical generic defect has $m<6a$. Consequently the companion lower bound $m>6a$ in this package proves the full ordinary tangent rank and hence the grid conclusion in this strip. This proof uses the Grassmann inequality (1) in the fixed-first note and the fractional interpolation test (4) in FRACTIONAL_PURE_ARM.md. It does not use a numerical bound on a Gale rank.

Use $A=a-1$, $B=b-1$, $D=d/L$, $n=\dim\pi_1J_i$, $f=\operatorname{rank}T(x_i,-,-)$, and $y=B-f$. In particular $m-n\le y$, $f\le w$, and $n\le A$. We have $a\ge715$ since $300a\le.42a^2$. Set $x=(E+1)/(ab)\le1.00334(1+D)/a$, using $L/b\le301/300$. Rounding gives $c/L>1/x-1>2$, hence $p<c$. Write $C_*=c/(c-L)$. Then
$$
 C_*-1<\frac{x}{1-2x}\le1.011(1+D)/a,\qquad C_*<1.003 .
$$
By the movement inequality with $p<c$,
$$
 H\le(1+C_*D)m,\qquad
 s>D w/C_*,\qquad d-s<C_*D(L-w).
$$
Indeed $(c-w)(H-m)\le(r-c)m-\nu-\sigma<cDm$, and $(c-w)s>(c-L)Dw$ follows from $\nu+(r-c)p-rs+(r-w)j\le w(d-s)$ using $r-c=cD+\sigma/L$. Subtract the latter lower bound for $s$ from $d$ to obtain the third estimate.

## Fractional second-arm lower bound

Take $v=E/B$, $e=\lfloor a/v\rfloor$, $t=\lfloor ev\rfloor$. Then $1\le e\le t\le a$, $tB\le eE$, and $t\ge a-5$ since $v<3$. Applying fractional pure-arm interpolation to the $m-n$ pure second directions gives $t(m-n)\le e H$. Since $e/t\le(1+1/t)/v$ and $1/t\le1.008/a$,
$$
 m-n\le \frac{B}{L}(1+1.008/a)(1+1.011D/a)m .
$$
In particular
$$
 n\ge \frac{a-1-2.023 b/a}{L}m>\frac{.148 a}{L}m. \tag{A}
$$

## Contradiction at large contact

If $m\ge6a$, then $y\ge m-n\ge5A$. Also $A/(sy)\le.01$: for $s\ge20$ this is immediate, while for $s<20$ we have $f\le w<C_*s/D<39$, so $y\ge b-40$. Use the own-kernel incidence inequality (1) and $L-w\le y+A$:
$$
 .99n\le\frac{d-s}{y}+\frac f s
 \le C_*\left(1.2D+\frac1D\right)<2.62 .
$$
Here the convex function in parentheses is at most $2.6$ on $[1/2,1]$. Thus $n\le2$. But (A) gives $n>.888a^2/L>2$ since $L/a^2\le .42+1/715$. This excludes the assumed contact size. A full-rank conclusion uses the independent lower bound as stated above, not (A) alone.
