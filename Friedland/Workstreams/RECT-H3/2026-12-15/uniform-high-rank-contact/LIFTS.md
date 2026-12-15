# Contact-lift consequences of the moving-span identity

Use the notation and assumptions of [the moving-span manuscript](../uniform-gale-rank-four-exclusion/HIGHER_RANK.md). Let $A,B,C$ be vector spaces of dimensions $a,b,c$, write $R_i=x_i\otimes y_i$, and take $z_i\in C$ general with the rows of $\Gamma$ spanning the relations among them. Thus $(F_i)$ corresponds to a tensor $T:C\to W$ with $Tz_i=F_i$. A generic choice of the $z_i$ and a basis of their relations realizes the same dense open conditions. The common kernel $C_0=\ker T$ has dimension $c-p$. Let $\sigma=rL-cE$ and $t'=t+\sigma$.

Choose local affine representatives of the projective pairs near the selected points. Write $U_i=(A/\langle x_i\rangle)\oplus (B/\langle y_i\rangle)$, of dimension $L$, and identify it with its image under $u\mapsto[dR_i(u)]$ in $W^*=(A\otimes B)/\langle R_j\rangle$. This is injective: modulo the tangent space at $R_i$ the other $r-1$ generic pairs project to independent rank-one tensors in dimensions $(a-1)\times(b-1)$, as $r-1\le (a-1)(b-1)$. The image is $K_i^\perp$.

Let $D_i:U_i\to P^*$ be evaluation against $P$, of rank $w=p-s$, so $\ker D_i=B_i$. Write $H_i$ for the Hessian of $F_i(x,y)$ at its critical point. Set $j=\operatorname{rank}(H_i|_{B_i\times B_i})$, $J_i=\operatorname{rad}(H_i|_{B_i\times B_i})$, $m=\dim J_i=L-w-j$. These dimensions are independent of $i$ on the symmetric generic open.

## Contact identity

The original tangent sum is
$$
 M((u_i,v_i))=\sum_i dR_i(u_i)\otimes z_i + R_i\otimes v_i,
 \qquad u_i\in U_i,\ v_i\in C.
$$
Its annihilator identifies with the Gale kernel, so $\dim\ker M=t'$. Every tensor $v\otimes e$ with $e\in C_0$ and $v\in A\otimes B$ annihilating $P$ belongs to $\operatorname{im} M$. Indeed, for each $T'\in\ker M^*$ we have $T'e\in P$ by differentiating the rank-at-most-$p$ pencil $T+\lambda T'$.

For every lift $M((u_i,v_i))=v\otimes e$, one has $u_i\in J_i$ for all $i$. Vary the configuration arbitrarily and extend $T$ in the kernel bundle. Its derivative $\dot T$ satisfies $\dot T(e)\in P$ by the tangent condition on rank $p$, hence $\langle\dot T,v\otimes e\rangle=0$. Differentiating $\langle T,M((u_i,v_i))\rangle=0$ with fixed lift coefficients gives $\langle T,\dot M((u_i,v_i))\rangle=0$. Varying $z_i$ shows $D_i u_i=0$. Varying the pair at $i$ along $\eta\in U_i$ gives
$$
 H_i(u_i,\eta)+(D_i\eta)(Tv_i)=0.
$$
Restricting to $\eta\in B_i$ proves the assertion. This also applies to all lifts of zero.

Consequently $\sum z_i\otimes J_i\subset C\otimes P^\perp$ contains $C_0\otimes P^\perp$, now with $P^\perp\subset W^*$. The map from $\bigoplus J_i$ onto this sum has kernel of dimension $t'$, since every zero modulo the radial span determines exactly one tuple $(v_i)$ by independence of the $R_i$. Projecting via $T$ gives the exact identity
$$
 rm=t'+(c-p)(E-p)+\dim\sum_i F_i\otimes J_i .
$$
In particular $(r-p)(w+j)+t\le p(c+E-L-p)$ by taking $p$ independent $F_i$.

If $p<c$, any $h+1$ of the $J_i$ span $P^\perp$: quotient $C$ by the span of the other $c-1$ vectors $z_i$. Their images $F_i$ span $P$ by full spark, so $C_0$ has nonzero image in the quotient and the asserted containment implies the result. The same holds for the larger $B_i$.

## Sharpened movement test when $p<c$

Write $k$ for the common matrix rank of $F_i$, $d_k=k(L-k)-r+1$. Then
$$
 t+hp-rs\le(p-s)(d_k-s),
 \qquad\text{equivalently}\qquad
 (p-s)(r-d_k+s)\le cp-t.
$$

First, $K_i\cap T_{F_i}\mathcal D_k$ has dimension $d_k$, where $\mathcal D_k$ is the variety of matrices of rank at most $k$. Indeed in the own-pair quotient of size $(a-1)\times(b-1)$ the rank-$k$ stratum is smooth of dimension $k(L-k)$. The other $r-1$ projected pairs are generic. The universal incidence of such a matrix with the $r-1$ scalar equations is smooth of codimension $r-1$ on the open where no other pair is separately killed: each equation has a nonzero derivative in its own pair coordinates. Our generic incidence point lies there, since otherwise by symmetry all other pairs would be separately killed, impossible because their first factors span the first quotient. Generic smoothness in characteristic zero gives the asserted tangent dimension in the fiber, discarding nondominating components. The ordinary rank tangent intersected with the own-pair subspace agrees with the quotient rank tangent by the complementary-block description.

For every derivative lift $X$ of the moving-span manuscript, $X_i$ belongs to this rank tangent, since the generic rank of each component stays constant. This also implies $P_i$ lies there: a tuple supported at $i$ with any value in $P_i$ is such a lift. Take $p-s$ labels and their $F_j$-span $A'$. The image space of maps $U:P\to W/P$ in that manuscript injects by restriction to $A'$. In fact if $U|_{A'}=0$, it factors through $P/A'$. Each remaining $P_i$ maps onto $P/A'$, and $U(P_i)$ annihilates $B_i$. As $r-p+s\ge h+1$ and those $B_i$ span $P^\perp$, the factored map vanishes. On each selected basis label $U(F_i)$ lies in the rank tangent projected modulo $P_i$, of dimension $d_k-s$. This proves the estimate.

These are paper-level necessary conditions, not a complete proof of rectangular H3.
