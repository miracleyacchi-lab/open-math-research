# A telescoping flag for the actual contact tensor span

**M.** In strict H3 with $c>L$, use the genuine generic-defect notation of uniform-high-rank-contact/{LIFTS,PROOF}.md: $P=\operatorname{im}T$, $p=\dim P$, $P_i=P\cap K_i$, $s=\dim P_i$, $w=p-s$, $J_i\subset B_i$ of dimensions $m$ and $m+j$, $m=L-w-j$, $S=\sum J_i$, $H=\dim S$, $n=\dim\pi_1J_i$, $t=m-n$. Set $Z=S^\perp\subset W$, $d_Z=E-H$, $Z_i=Z\cap K_i$, $g=d_Z-w$. All background paths here are under Friedland/Workstreams/RECT-H3/2026-12-15 at fc4491bbedbd05bc0d8fc3bcf819d26e5ab588f9. At both support ranks the following is necessary:
$$
 \boxed{\quad g\,t\ \le\ rm-\nu-\sigma-(c-w)H .\quad} \tag{1}
$$
Here $\nu>0$ is actual tangent corank and $\sigma=rL-cE$. No genericity of the individual unknown contact planes as independently sampled Grassmannian points is assumed.

## Upper bound including full support

For $p<c$ one has $Z=P$. For $p=c$, $s=c-w>1$ because $m>0$ and $c>L$. By non-equality-routing-and-bounded-obstructions/CONTACT_REFINEMENTS.md, $\sum B_i=S$ at full support as well. Hence $B_i=K_i^\perp\cap Z^\perp$ and $\dim Z_i=g$. We use omitted-label-and-gale-displacement/MIXED_RADICAL.md: for every $G\in Z_i$, $H_G(B_i,J_i)=0$.

Write $M_P=\sum P_i\otimes J_i$, $M_Z=\sum Z_i\otimes J_i$. Then
$$
 M_Z\cap(P\otimes S)=M_P.
$$
For the nontrivial inclusion, take any linear map $U:P\to S^*$ annihilating $M_P$, lift to $P\to W/P$ and further to $\widetilde U:P\to W$. By the exact movement proof in uniform-high-rank-contact/PROOF.md, there is an incidence tangent with $\dot T=\widetilde U T$ and all pair velocities $\eta_i\in B_i$. Integrate on the smooth generic open. The derivative of $Z$ in the ambient form space restricts on $P$ modulo $Z$ to $U$, since the moving $P$ sits in the moving $Z$. More precisely the ambient Grassmannian derivative maps $Z$ to ambient forms modulo $Z$; each $G\in Z$ can be extended as a moving member, and its derivative kills all marked radials because $G$ annihilates every $\eta_i\in B_i$. Thus its derivative lies in $W$ and yields a map $Z\to W/Z=S^*$. For $G\in Z_i$ choose the extension inside the constant-rank family $Z_i$. Differentiating pair singularity against an element of $J_i$ gives zero by the displayed mixed radical vanishing. Therefore this derivative annihilates $M_Z$ and extends $U$. This proves the intersection claim by duality.

By the exact contact identity and projection to $(Z/P)\otimes S$,
$$
 \dim M_Z\le\dim M_P+(d_Z-p)H
          =rm-\nu-\sigma+(d_Z-c)H.
$$
Indeed the exact identity for $M_P$ subtracts $(c-p)(E-p)$, equal to $(c-p)H$ since either $p=c$ or $H=E-p$.

## Telescoping lower bound

Let $V_k=\bigcap_{i\le k} Z_i$ with $V_0=Z$, $\Delta_k=\dim V_{k-1}-\dim V_k$, and $D_k=\dim\sum_{i\le k}J_i$, $D_0=0$. For any prescribed subset these dimensions depend only on its size, by permutation symmetry and genericity in the irreducible family; $\Delta_k$ is nonincreasing. Also $\Delta_1=w$. Write $B=b-1$, $K=\lceil E/B\rceil$. We have $K\le a$ since $E<ab/2$, and $K<r$. The selected $K$ independent first marks force $V_K=0$: forms annihilating their full first slices descend to the first quotient of size $(a-K)\times b$, where the other $r-K$ generic products span since $KB\ge E$. In particular $\Delta_{K+1}=0$.

For $k<K$, the first $k$ pure-second arms sum directly in $W^*$, again by the first quotient, this time because the $r-k$ remaining products are independent in $(a-k)\times b$ when $kB\le E$. Hence $D_k\ge kt$. Omitting any single label leaves the full span $S$: otherwise by symmetry each $J_i$ contributes a vector outside all the others, giving $r$ independent vectors, whereas $H\le E<r$.

Filter $M_Z$ by $V_k\otimes S$. In the $k$th associated quotient, lying in $(V_{k-1}/V_k)\otimes S$, the first $k-1$ labels supply the full coefficient space tensored with the first $k-1$ contact planes' sum, of dimension $\Delta_k D_{k-1}$. For each $j>k$, the coefficient projection of $V_{k-1}\cap Z_j$ has dimension $\Delta_{k+1}$, by comparing the intersections with and without label $k$ using symmetry. Modulo the first contact sum, choose a basis from vectors of the remaining $J_j$ with $j>k$, possible by the omission property. Each such basis vector carries at least $\Delta_{k+1}$ coefficient directions independently. This contributes a further $\Delta_{k+1}(H-D_{k-1})$. These are lower bounds, not presumed equalities of projected spans.

Adding the associated quotients gives
$$
 \dim M_Z\ge gH+\sum_{k=1}^K(\Delta_k-\Delta_{k+1})D_{k-1}
 \ge gH+t\sum_{k=1}^K(k-1)(\Delta_k-\Delta_{k+1})=gH+gt .
$$
The upper bound now gives (1).

## Removing the leading high-ratio loss

Whenever $H\ge v't$ with $v'\le v=E/b$, (1), $c-w-t=c-L+j+n>0$, and $\nu>0$ imply
$$
 0< rn+[r-E+w-(c-w-t)v']t .
$$
The coefficient at $v'=v$ is exactly
$$
 -(a-2)(a-2v)+\sigma/b+w-(j+n)v,
$$
by $rL-cE=\sigma$. For $a\ge13$ the compressed pure-second interpolation bound gives $c(v-v')\le4a$. In particular on sequences with $Q=E/L=o(a)$ and $b=o(a^2)$ a hypothetical defect must have
$$
 rn>(1-o(1))a^2(m-n).
$$
This is a necessary restriction, not by itself the unrestricted H3 theorem. It follows because $v\le2Q$, $w\le L$, and $\sigma/b<a$. The improvement comes from the genuine simultaneous contact tensor filtration, not from assuming full rank of a relaxation.
