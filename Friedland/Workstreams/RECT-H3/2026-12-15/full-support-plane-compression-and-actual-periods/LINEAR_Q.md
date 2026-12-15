# Higher layers at linear $E/L$, including full Gale support

**M.** In the strict H3 range suppose
$$
 a\ge10^{10},\qquad 2\le Q=E/L\le a/300000,\qquad
 \frac{a^2}{120Q}\le b\le\frac{4a^2}{5Q}.
$$
Then the ordinary critical tangent map is surjective, yielding the H3 integer-grid witness. This replaces both the sublinear upper bound on $Q$ and the restriction $p<c$ in the earlier higher-frame argument. The key is to compress planes, with a scalar relation budget of order $m$ even when $Q$ is large.

Write $D=Q-1$, $d=E-L$, $A=a-1$, $B=b-1$, $N=ab$, $n=\dim\pi_1J_i$. Suppose generic defect. Set $S=\sum J_i$, $H=\dim S$, $Z=S^\perp\subset W$. Rounding gives $c/L>1/\xi-1$ for $\xi=(E+1)/(ab)<1.000401Q/a$. In particular $c>2L$ and $b\ge2500a$. Put $C_*=c/(c-L)$; then $C_*-1<1.001Q/a$, $C_*<1.00001$. If $p<c$, the previous contact lift gives $H=E-p,\ Z=P$, and exact movement yields $H<(1+C_*D)m$, $s>D w/C_*$. If $p=c$, then $s=c-w\ge c-L>1$, so the full-support refinement gives $\sum B_i=S$ and $(c-w)H\le rm-\nu-\sigma\le cQm$. In both cases $B_i=K_i^\perp\cap Z^\perp$ and
$$
 H<C_* Q m,\qquad s_Z=\dim(Z\cap K_i)=E-H-w .
$$
The strict upper bound also holds for full support since $w<L$ ($m\ge1$).

Using fractional pure-arm interpolation with $v=E/B$, $e=\lfloor a/v\rfloor$, $t=\lfloor ev\rfloor$ gives $m-n\le(e/t)H$, $1/t<1.00001/a$. Keeping $H<(1+C_*D)m$ for $p<c$ gives $n>.19am/L$ as before. For $p=c$ use the weaker $H<C_*Qm$, but now $c\le E$ forces $Q^2>a/2$ by the rounding inequality ($1.000401Q(Q+1)>a$). Thus even with the larger coefficient $1.00001+1.001Q$, the loss in $nL/m$ is at most $(1.00002+1.002Q)b/a$, which is less than $.802a$ by $Qb/a^2\le .8$. Hence $n>.19am/L$ also in this case.

## Aggregate upper-contact bound at both support ranks

Suppose $m\ge .36\sqrt N$. Then $n>.0764\sqrt{aQ}>41Q$, since $L/(a\sqrt b)<.895/\sqrt Q$ and $\sqrt{a/Q}\ge\sqrt{300000}$. Use the small-frame incidence of the preceding higher-frame note, with $U\subset P_i$ and $s_0=\min(s,\lfloor A/3\rfloor,\lfloor B/(2A)\rfloor)$. Its independent-frame and rank assertions apply without any support condition: indeed $b\ge2500a$, $d/(AB)<.000004$, and so the old count $R=r-1>.99 AB$ and every nonzero member of $K_i$ has rank $>.99 A$ by the same dimension calculation. Its conclusion remains
$$
 (s_0n-h_0)(B-h_0)\le s_0(d-s_0)+n(A-n).
$$
This gives $h_0>.95s_0n$ by $2d/(nB)+2A/(s_0B)<.05$. The normalized frame on the fixed-$T$ fiber has at least $h_0$ independent first jets in its first $s_0$ components. The vector-valued monomial argument from the aggregate first-layer note therefore gives a lower bound
$$
 \dim\mathcal M\ge s(r+H)+(.45/41)s_0 n(r+H).
$$
Here the radial span contains the original $r$ radials and their $J_i$ derivatives spanning $S$ modulo them; only the lower bound $r+H$ is needed, including at full support. The degree $40$ shadow condition holds since $n/2>.0382\sqrt{aQ}\ge.054\sqrt a$ and $(.054\sqrt a)^{40}/40!>a^3\ge N$ for $a\ge10^{10}$.

If $p<c$, the exact radial upper bound is $rs+pH-\dim\mathcal U_J$. If $p=c$, the original fixed-$T$ shadow upper bound is $p(N-p+c)-\nu-r(2w+j)$ and gives instead
$$
 \dim\mathcal M-s(r+H)\le rm-\nu-\sigma-sH\le(p-s)H=wH ,
$$
using the full contact identity. In both cases $(.45/41)s_0nr\le wH$. But $s_0>600w/(1.00001L)$: for the $s$ term of the minimum use either $s>D w/C_*$ or $s\ge c-L$, and the other two terms exceed $600$. The inequality then contradicts $H<1.00001Qm$, $n>.19am/L$, and $ar/L^2>1.24Q$ exactly as in the earlier calculation. Thus $m<.36\sqrt N$.

## Compress actual planes rather than independent lines

Since $m/L\le .36\sqrt{a/b}\le.0072$, the enlarged frame size satisfies
$$
 s_Z=d-(H-m)+j>d-C_*Qm>.985D L .
$$
Here $Q/D\le2$. Put $e_0=\lfloor .8\sqrt N\rfloor$. Then
$$
 \min(a(m+j)-H,e_0)s_Z>H w .
$$
Indeed $a(m+j)-H\ge(a-C_*Q)m>.999am$, and $e_0>.799\sqrt N>(.799/.36)m$; each lower bound times $.985DL$ exceeds $C_*Qm L$.

Select $a$ labels with a total of $\min(a(m+j), H+e_0)$ tangent directions, spread as equally as possible over their $B_i$. Each local chosen dimension is at most $b-a$, since $(H+e_0)/(ab)\le (.360004Q/a+.8/a)\sqrt{a/b}<3\cdot10^{-8}$. Thus selected tangent lifts are independent modulo their radials by the previous plane-selection argument: the selected first factors form a basis, and the generic second projection at each label is disjoint projectively from the other selected second marks by symmetry. Keep a basis of their projected span plus at most $e_0$ further vectors. The strict displayed inequality gives a nonzero tensor relation with coefficients in the $Z\cap K_i$ at those labels (the scalar span dimension is at most $H$). The moving-subspace radial correction places all outside coefficients in their actual $K_i$. It applies to this $Z$ at full support, without an assumption $p<c$. A general relation gives all outside coefficients nonzero by symmetry, since selected independence ensures some is nonzero. Their span dimension $e_*$ is at most $e_0$ by the scalar nullity of the selected list.

Apply the sequential incidence (3) of LONG_RADIAL.md with $R_0=r-a$. This estimate applies to any such equivariant outside tuple; it uses neither contact geometry nor a bound on the number of original selected labels. There $q=f_0+z\le e_*+a\le .82\sqrt N$, $N-R_0+a\le1.002Qb$, $k'>.99a$, $M>.49a^2$. Thus $b-2q\ge .9672b$, so the left side exceeds $.47a^2b$. Its right side is at most
$$
 (1.002Qb)(.82\sqrt N)+a(.8\sqrt N)^2/4
 <a^2b\big(.822\sqrt{.8Q/a}+.16\big)<.162a^2b .
$$
This contradiction excludes every support rank. A nonzero full minor of the original geometric tangent matrix has total degree at most $2abc$, so interpolation on $\{0,\ldots,2abc\}$ coordinatewise gives the H3 witness.

**O.** The conclusion is a higher-layer strip, not uniform in all $a,b,Q$. It uses the aggregate-frame argument, the small-frame incidence, the full-support contact refinement, and the unrestricted moving-subspace radial correction, not a generic replacement for the enlarged $Z$. No Lean or source submission is made.
