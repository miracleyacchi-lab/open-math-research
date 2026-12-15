# A whole unbounded band without any Gale rank restriction

Use the [vertical contact-shadow theorem](CONTACT_REFINEMENTS.md) and the [auxiliary submersion test](DUAL_SUBMERSION.md). Write $N=ab$, $L=a+b-2$, $E=N-r$, $d=E-L$, $h=r-c$, $\sigma=rL-cE$. We prove the true tangent-fill conclusion for the following subregion of strict rectangular H3, **without any upper or lower restriction on the unknown rank $p$**:
$$
 a\ge10^6,\qquad b-a\le\sqrt a/100,\qquad
 c\ge1000\,a^{3/2},\qquad d\ge3 . \tag{A}
$$
Only the base inequalities of strict H3 are implicit. Constants are for transparent estimates, not optimized. The argument also reduces the region with the first three conditions alone to $d\le2$.

## Movement and vertical compression

Assume a generic defect. Put $x=\sqrt a\ge1000$. Then $N\le1.01 a^2$, $L\le2.01a$ and $r\ge Nc/(L+c)>.999N$. We have $E\le NL/c< .003 ax<c$, so $p<c$. Write
$$
 D=E-p,\quad \alpha=h/(c-w),\quad
 \Delta=(a-1-k)(b-1-k),\quad n=N-p.
$$
Here $w=p-s$, $m=L-w-j$, $j$ is the restricted Hessian rank, as in the common contact theorem. We have $m\ge1$: otherwise all $J_i$ vanish, whereas any $h+1$ of them span $(W/P)^*$, nonzero since it contains the left labels. The projection bound $d_k\ge s$ reads $D-m\ge j+\Delta$. The sharpened movement inequality, by direct substitution $d_k=d-\Delta$ and $\sigma=rL-cE$, yields
$$
 (c-w)(D-m)+\nu+\sigma+w\Delta\le h m.
$$
In particular $\Delta\le D-m<\alpha m$ and $D<(1+\alpha)m$. Since $w\le L$,
$$
 \alpha\le N/(c-L)<.0011x,\qquad 1+\alpha<.0021x.
$$

Put $\delta=\rho-s=m-L+2k+\lambda$. By $\lambda\ge0$ and $(L-2k)^2=(b-a)^2+4\Delta$,
$$
 \delta\ge m-(b-a)-2\sqrt{\alpha m}.
$$
If $\delta\ge4$, take degree $z=\lceil(24n)^{1/4}\rceil$. Then $z+1\le 3x$ and $\binom{\delta+z}z\ge\binom{4+z}4\ge n$. The vertical estimate and normalized growth give
$$
 \frac{\delta n}{z+1}\le g_{\delta+1}(n)-n
 \le wD \le L(1+\alpha)m .
$$
As $n\ge r>.999N>2L(1+\alpha)(z+1)$, this gives $\delta<m/2$. Thus
$$
 m\le\max\{6,4(b-a),64\alpha\}.
$$
Indeed exceeding the maximum makes $\delta>m/2>3$ and so triggers the contradiction. It follows that $m<.08x$, and $D<.0002a$.

## Dual feedback

Take $t=\lfloor4a/5\rfloor$, $R=r-t$. For **every** $1\le q\le D$ one has $q<t$ and the sharp auxiliary test applies. Indeed $R>.99N$; if $k'\le.9a$, then $(a-k')(b-k')\ge .01N$, so $k'(a+b-k')\le .99N$ and the minimum $K$ of that test is greater than $.9a$. For $e=t-q$ one has $R-e+1>.98N$, whence $2K(R-e+1)>1.764 aN>eN+(e-1)R$.

Use the actual dual Gale rank $q\le D$. Its test $t(L-1)\ge(t-q)(E-q)$ implies
$$
 d\le q+\frac{qL-t}{t-q}<4q\le4D,
$$
since $L\le2.01a$ and $t-q>.79a$. Thus $d<.0008a$. From $hE=rd+\sigma$ and $0\le\sigma<L+c<2r$, we find $h/r<(d+2)/E<.001$. It follows that $c-w\ge r-h-L>.99r$ and
$$
 \alpha<\frac{d+2}{.99E}\le \frac{d+2}{a}<.001 .
$$
Feed this back: $m\le.04x$, $D<.041x$, $d<.164x$, and hence $\alpha<.17/x$. Consequently $0\le D-m<\alpha m<1$; by integrality $D=m$. Now $j=\Delta=0$ and $d=s$, so $\dim(P\cap K_i)=\dim K_i$ for every label. Therefore the nonzero annihilator $(W/P)^*$ lies in **every** $K_i^\perp$.

A generic common nonzero line in this annihilator yields the same dual test with $q=1$: the choice is made in a projective bundle over the generic incidence open, still irreducible and symmetric under permutations. The argument used no Gale relation beyond the tangent lines themselves. This time
$$
 (t-1)d\le L-1<3(t-1).
$$
Hence $d\le2$, contradicting (A). This proves the stated subregion. It does not by itself remove the final small deficits outside (A), nor prove unrestricted rectangular H3.
For instance this region contains $b=a,\ c=\lfloor a^2/2\rfloor$ for every integer $a\ge4{,}000{,}001$: then $c\ge1000a^{3/2}$, $c<(a-1)^2$, and $E=\lfloor NL/(L+c)\rfloor\ge 3a$, hence $E-L\ge3$. These examples illustrate nonemptiness of the unbounded band, not a claim of historical novelty.
