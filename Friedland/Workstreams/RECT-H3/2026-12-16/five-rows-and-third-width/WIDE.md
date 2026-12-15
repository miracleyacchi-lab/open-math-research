# Mixed routing at quadratic width, with no modular gate

**M.** In the strict long-third H3 range put $L=a+b-2$, $t=c-L$, $R=\lceil abc/(L+c)\rceil$, $E=ab-R$ and $\sigma=RL-cE$. We prove full actual tangent rank and the integer witness whenever
$$ a\ge130,\qquad b\ge a^2,\qquad 30\le t\le b/3 . \tag{1} $$
The geometric inputs are the genuine mixed proof (including triangle incidence), SECTOR §3 and the cubic-root normalized theorem. No finite certificates are used. The proof needs no lower bound on $D$ relative to $a$.

## 1. Centering without any avoidance of residues

Use the balanced cyclic count notation of the first-interior mixed proof, in particular $R=am+h,\ M_i=m+u_i,\ K_i=b-M_i,\ D=2m-b,\ d_i=D+u_i+u_{i+1}$ and $\ell_g=t-D+a-2-u_g-u_{g-1}$. Full, primary and secondary destinations are $i+1,i+2,i+3$. Use its same supplies and demands and cyclic sums $C_i-C_{i-1}=S_i-X_{i+2}$. Their range is at most $2b+t+6a\le4.761m$, since $m\ge b/2\ge65a$ by the bounds below. Now put $j=\lfloor2h/a\rfloor$ and
$$ y_i=C_i+\left\lfloor(D+j+1/2)m/2-(\max C+\min C)/2\right\rfloor . $$
Send $y_i$ individual derivatives to $B=i+3$ and the others to $A=i+2$. Write $y_i=q_i d_i+r_i$ with $0\le r_i<d_i$. Use $\epsilon_i=\mathbf1_{r_i>0}$ mixed labels, and $p_{i,B}=q_i,\ p_{i,A}=M_i-q_i-\epsilon_i$ regular labels. The cyclic equations give exact delivery as before.

Set $r=t/b$. Critical rounding gives
$$
 \frac{bt}{2L+t}-2<D<\frac{bt}{2L+t}+\frac2a,\qquad
 D\ge13,\quad 2D\le t,\quad D/m\le.251,\quad m\ge8450 .
$$
Indeed the lower bound is minimized at $t=30$ and is then at least $30/(2+2/130+30/130^2)-2>12$. The upper bound uses integrality and $D<b/7+2/a$. Substitution gives $\ell_g\le rm+1.2a+1\le.353m$, while $\ell_g\ge a-4+t/2\ge141$. Also
$$ \ell_g-d_i-1\ge a-7\ge123 . $$
For either regular size $p$ of donor $i$, since $|d_i-D-j-1/2|\le1/2$,
$$ |p-m/2|\le2.633m/D+2,\qquad .297m\le p\le.703m . $$
When $D\ge25$ we have $p\ge.394m$; when $D<25$ we have $\ell_g\le p$ too, since $t<(D+2)(2L+t)/b<62$ and $\ell_g\le a+t$. Thus for every group
$$
 \ell_g\le p\le K_g,\qquad p-d_i\ge .14m,\qquad
 3(D+2)\le m,\quad 2(D+2)\le K_g . \tag{2}
$$
For the difference bound use $d_i\le.252m$ for $D\ge25$ and $d_i\le26$ otherwise.

## 2. A zero mixed label and freely projected supplements

Use the same actual cluster geometry as the mixed proof with this convention. If $r_i=0$ there is **no exceptional label**. In constructing the physical decomposition $Z=Z_A\oplus Z_B$ and the two embeddings $A_W,B_W$, take auxiliary sizes $\dim Z_A=1$, $\dim Z_B=d_i-1$, both positive and at most $d_i-1$. Use any two distinct nonzero coefficients $\alpha,\beta$. The resulting incidence just prescribes a decomposition of the genuine full kernel into the two regular label groups. Full slopes have only the two clusters. No mixed directions or ordinary rows are counted at any absent label. For $r_i>0$ use exactly the mixed construction.

The simultaneous triangle-plus-leaf argument of that proof is unchanged: for an active donor the projected regular data $Y,T$ and the rank-$r'$ map $F$ are free, with $r'$ the real or auxiliary size for this target. The unassigned group of size $\bar p$ has ordered basis in a projected span containing $\operatorname{im}G$ of dimension $d_i$, with $\bar p-d_i$ independently general supplement vectors. In the quotient lift the final surjectivity is
$$ \min(K_g,p+r'+\bar p-d_i+\epsilon_i)=K_g $$
since $p+\bar p+\epsilon_i=M_i$ and $M_i-d_i=K_{i+1}\ge K_g-1$. This is why the positive auxiliary size is used even when there is no mixed test. The free supplement directions can be chosen independently of the regular and mixed tests at this receiver.

For a donor supplying only ordinary rows here, choose in each of its regular groups a basis extending its marked $d_i$-space. The numbers of added vectors are the two respective $p-d_i$. Together they complete the two disjoint marked spaces to dimension $M_i-\epsilon_i$ inside $U_i$. All these supplement vectors may be taken general, since the only requirement beyond their cumulative counts is independence modulo the two marked spaces, an open condition. Their projected vectors are therefore jointly general in $V_g$ since $P_g|_{U_i}$ is onto. This works also if the combined list is longer than $K_g$; it is not required to be independent after projection. Varying the ordered bases within the two resulting physical spans induces the two coefficient embeddings for the prescribed physical splitting. When present, the exceptional ordinary-only column is a free basis extension. Thus we do not attempt to place identical reserve directions in both groups of one donor.

## 3. Completing every receiver

Fix $g$ and abbreviate $K=K_g,\ell=\ell_g$. Write $T$ for the number of tests in the two active regular groups and $h_*$ for that number plus all their actual mixed tests, counting the ordinary row at each incoming evaluation. Then $h_*\le K\ell$: all $K\ell+\sigma_g$ rows include at least $(a-2)m-2(m+1)$ unassigned ordinary labels, while $\sigma_g\le(2L+t)/a+1\le.04m$. Also $h_*-T\le2(D+2)\le.504m$.

By (2), the original cubic-root and private middle-column pooling tests apply at third lengths $\ell,\ell-1,\ell-2$, since $p\ge\ell$ and $\ell-d_i-1\ge123$. In particular the regular tests attain rank $\min(T,K'\ell)$ in every projected middle dimension $K'\le K$ by the same free private-column argument (including a last capped column). The independent mixed-slot argument of the first-interior proof §4 now gives rank $h_*$ for the indicated tests. The resulting span is denoted $H$.

The remaining ordinary regular labels occur in groups, each an ordered basis in the sense of §2. For any nonempty subcollection of $s$ such groups, let $v$ be the total number of their freely projected supplement vectors, so $v\ge.14ms$. The sum of the associated whole group spans contains a general $\min(K,v)$-plane independent of the regular tests. If $v\ge K$ it fills the middle space. Otherwise projection away from it shows that the increment beyond $H$ obtained by tensoring those group spans with the whole third space is at least
$$
 \min\{K\ell-h_*,\,v\ell-(h_*-T)\}
 \ \ge\ \min\{K\ell-h_*,\, .703ms\}.
$$
Indeed $\ell\ge141$. This more than covers the lesser of the remaining codimension and the total group sizes in the collection.

The independent-representatives test applies with one copy of a group's product span per desired ordinary label, discarding any surplus before applying it. It also gives actual decomposable choices: each product span is spanned by its decomposable vectors, and a nonzero minor on arbitrary representatives is multilinear in the representatives, hence nonzero on some decomposable choices. Their middle vectors lift to the indicated physical group spans, and the resulting rank open intersects the ordered basis opens there. This does not alter the active rows, as in §2. All remaining exceptional ordinary labels vary freely and fill any last codimension until saturation. The exact row budget $K\ell+\sigma_g$ proves full rank.

These are simultaneous rank opens on the common irreducible incidence charts, including the no-mixed convention. Lifting the genuine perturbations and interpolating the resulting nonzero full minor proves (1). The conclusion is a uniform geometric theorem, not an assertion for $t<30$ or $t>b/3$ outside the other established gates.
