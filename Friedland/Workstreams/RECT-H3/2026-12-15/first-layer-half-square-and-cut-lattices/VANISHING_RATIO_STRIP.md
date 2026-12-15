# Independent all-rank extension down to a vanishing budget ratio

**M.** For
$$
 a\ge10^6,\qquad a^2/120\le b\le 9a^2/20,\qquad
 20/\sqrt a\le D=(E-L)/L,\qquad E\le2L-3,
$$
the ordinary tangent map has full rank and gives an integer-grid witness. This uses the upper-bound argument of the first-slice strip and the exact radial kernel and sequential incidence of LONG_RADIAL.md. In particular it does not rely on a lower bound valid only for $D\ge1/2$.

Suppose a generic defect. The first-slice strip notation and the bounds up through its fractional second-arm estimate still hold: they used $0<D\le1$, $a\ge715$, $b\ge300a$, not the narrower upper bound on $b$ or the lower bound on $D$. Here and below $N=ab$. Thus $c>E$, $p<c$, $C_*<1.003$ and
$$
 n\ge\frac{a-1-(1.008+1.013D)b/a}{L}\,m.
$$
In particular $n>0$. We claim $m<.14\sqrt N$. If $y=B-f<5A$, then $m\le y+n<6a<.066\sqrt N$. Otherwise $A/(sy)\le.2$ and the own-kernel test gives
$$
 n\le \frac{1.003}{.8}(1.2D+1/D).
$$
For $D\ge1/2$ the upper bound is less than $3.27$ while the lower bound exceeds $.089am/L$, so $m<37L/a<.026\sqrt N$. For $D<1/2$ the upper bound is at most $(1.003/.8)(.6+\sqrt a/20)<.064\sqrt a$, while the lower bound exceeds $.318am/L$. Thus $m<.202L/\sqrt a<.14\sqrt N$, using $L/(a\sqrt b)\le\sqrt{.45}+1/\sqrt b<.672$.

Set $u=H-m\ge0$. The movement estimate gives $u<C_*Dm$, hence $s=d-u+j>.998d$ since $m/L<.14\sqrt{120/a}$. Take
$$
 t=\lfloor (u+1)p/s\rfloor+1
 < 2.02m+2.01/D+2 <.284\sqrt N.
$$
Here $(1+D)C_*/.998<2.02$, $(1+D)/.998<2.01$, and $2.01/D+2\le .1005\sqrt a+2$. Take a general $(u+1)$-plane in $\sum J_i$ and intersect it with each $J_i$ in a line. Each selected line has nonzero first velocity since $n>0$, simultaneously by Grassmannian openness. The equivariant long-selection independence argument of LONG_RADIAL.md applies since $2t<b$ and $r-t\ge b$. The exact radial kernel then produces a nonzero outside list of symmetric coefficients with span dimension $1\le e\le t$: indeed $ts>(u+1)p$. The same argument also applies to $u=0$.

Use (3) in the sequential incidence section of LONG_RADIAL.md. In that formula let $R=r-t$, $f_0$ denote its first-image dimension (not $f$ above), $q=f_0+z\le e+a$, $k'$ the outside coefficient rank, and $M=\sum_{i=1}^a\min(i-1,k')$. We have
$$
 q<.296\sqrt N,\qquad N-R+a=E+t+a<2.01b,\qquad
 k'>.99a,\quad M>.49a^2 .
$$
Indeed $\sqrt{a/b}\le\sqrt{120/a}<.011$; a matrix of rank $k'\le.99a$ would give $(a-k')(b-k')>.009N>N-R$, contradicting the generic radial rank bound. Summing just the increments up to $\lfloor .99a\rfloor$ with the remaining constant tail gives the stated $M$. Consequently (3) would require
$$
 .48a^2b < M(b-2q)
 \le (N-R+a)q+af_0(e-f_0)
 \le 2.01b(.296\sqrt N)+a(.284\sqrt N)^2/4
 <.43a^2 b ,
$$
since $\sqrt N/a^2=\sqrt b/a\le\sqrt{.45}$. This contradiction excludes the defect. The nonzero full minor of the genuine tangent matrix has total degree at most $2abc$, so interpolation in each factor coordinate on $\{0,\ldots,2abc\}$ supplies the required witness. No computation of sample ranks is used for this implication.
