# Uniform contact-size consequence of OMITTED_IDENTITY and GRASSMANN_NORMAL

**M.** In every strict format with $a\ge40,\ c\ge2L$, a hypothetical generic defect has $m>a/25$, independently of the aspect, support rank and slack, including $E<2L$. This is an obstruction-size bound, not tangent surjectivity.

Use $J_i$ from uniform-high-rank-contact and their $H,m$ as in CONTACT_PLANES.md §1. The case $E=L$ has $K_i=0$. Otherwise put $x=E/L>1$. A true tangent relation implies $m\ge1$. Write $u=H-m$. We use
$$
 H\le rm/(c-L),\qquad (c-w)u+\nu+\sigma\le(r-c)m\quad(p<c),
$$
where $w$ is the original support derivative rank, at most $L-m$. For later use, $(c-L+m)H\le rm-\nu-\sigma$ also holds: for $p=c$ this is the vertical shadow bound, and for $p<c$ add $(c-w)m$ to the second inequality. Since $K\ge r/L\ge a/3$ and $r\ge2N/3$, (N) forces $e\ge 2rK/(N+r)\ge4a/15$ (use $2K\le L$). We will use the compressed criterion with
$$
 q=\lfloor tM(L-m)/(E-H)\rfloor+1
$$
and force $q\le a/4$. Assume $m\le a/25$. Thus $L\ge1.95a\ge78$.

If $x\ge2$, then $r/c=x+\sigma/(cL)<x+.02$, and
$$
 H/m\le2(x+.02),\qquad H/m\le 2a/3.
$$
For the second bound use $r\le Nc/(L+c)+1$ and $c\ge2L$ to get $r/(c-L)\le 2N/(3L)+1/L\le 2a/3$ since $a(a-2)\ge 3/2$. Put $s_0=E-H-L+m$, $z=E-H$. We have $s_0\ge (x-1)L-(2x-.96)m>.93(x-1)L$. Thus $H(L-m)/(ms_0)<4.35$. Take $M=m$, $t=\lfloor Hz/(ms_0)\rfloor+1\le2a/3+5.35$. Then $t+m\le a$, and $tm s_0>Hz$ gives the compressed criterion with $D_0=H$. Moreover
$$
 q\le H(L-m)/s_0+m(L-m)/z+1<5.35m+1\le a/4 .
$$
This contradicts (N).

If $1<x<2$, then $p<c$ and $u<2(x-1)m$ by the second movement bound, using $r-c=c(x-1)+\sigma/L$. If $u=0$ then all $J_i$ are the same nonzero subspace, impossible by COMMON_TANGENT.md ($r\ge 2N/3>5L+11$). For $u\ge1$ we have $s_0=(x-1)L-u>.95(x-1)L$. Take $M=1,\ D_0=u+1,\ t=\lfloor D_0 z/s_0\rfloor+1$. Then
$$
 t\le u+2+(u+1)(L-m)/s_0<6.22m+2,\qquad
 q\le (u+1)(L-m)/s_0+2<4.22m+2 .
$$
Indeed $u+1\le2u<4(x-1)m$. This gives $t+1\le a,\ q\le a/4$, and $ts_0>D_0z$ proves the compressed criterion, again impossible.

**M, comparison on a negative ray.** For $a=12,\ b=52v,\ c=117v,\ v\ge10$ integral, one has $m\ge4$ under defect. Direct substitution gives $N=624v,\ L=52v+10,\ r=432v-25,\ E=192v+25,\ \sigma=95v-250$ (verify $0\le\sigma<L+c$), $3L<E<f(4)$, $K=9$. The left side minus right side of (N) is increasing in $e=1,\ldots,8$ and at $8$ is $-608v+244$. But $H\le(rm-\sigma-1)/(c-L+m)$ yields $H\le5,12,18$ respectively for $m=1,2,3$. With $t=9,\ M=m,\ D_0=H$, the same choice of $q$ gives $q\le3,5,8$ respectively by substitution. Each satisfies the compressed criterion; $t+M\le12$ gives independence. Thus all three contact sizes are excluded.

To isolate the logical improvement, take the *formal* data $m=3,H=18$ here, without postulating that a defect realizes them. The elementary count $e(N-e)+r(e-1)\ge2rK$ passes for $e=8$ whereas (N) fails. The short mixed-plane test (3) of CONTACT_PLANES.md with any $M\le3$, $t+M\le12$ cannot exclude those data: if $M=1,2$ or $M=3,t\le8$, either $e_0=tM-H\le0$ or $e_0(E-H)\le tM(L-M)$. For $M=3,t=9$ the old auxiliary test fails at $e_0=9$, even at the compressed $q=8$, with $R_0=r-9,\ K_0=9$ and $2K_0(R_0-7)<8N+7R_0$. This compares specific inequalities, not the union of all earlier proofs. Neither the ray nor the uniform bound eliminates larger contact.
