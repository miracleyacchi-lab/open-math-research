# Contact, support and shadow refinements for arbitrary Gale rank

Use the generic incidence point and notation of [the common contact proof](../uniform-high-rank-contact/PROOF.md) and [local shadow](../all-equality-and-negative-transfer/CONTACT_SHADOW.md). In particular $\nu$ is the right nullity, $\nu'=\nu+\sigma$ the left nullity, $h=r-c$, $p=\dim P$, $q=\dim Q$ for a general left relation $\beta=(\beta_i)$, $P_i=P\cap K_i$, $Q_i=Q\cap K_i^\perp$, $s=\dim P_i$, $s'=\dim Q_i$, $w=p-s$, $B_i=K_i^\perp\cap P^\perp$, $J_i$ the common contact radical, $j=L-w-\dim J_i$, $m=\dim J_i$, $\rho=p+2k+\lambda-2w-j$. Distinguish $Q_i$ here from the row spaces in the rank-five sequential count. Put $\delta=E-p-q\ge0$.

## Joint cost in the noncontained count

The nonbasis coefficient and pair variables at each remaining label are a critical point of $(u,x,y)\mapsto x^t u y$, $u\in P$. In local pair charts the equations are vanishing of all partial derivatives; the derivatives in $u$ supply the radial equations and make the missing homogeneous coordinates in the other derivatives automatic. The Jacobian is the block Hessian with diagonal blocks $H_{F_i},0$ and off-diagonal $D_i,D_i^*$. It has rank $2w+j$ by elimination of the rank-$w$ off-diagonal block and restriction of $H_{F_i}$ to $B_i$. The tangent-dimension bound thus charges $2w+j$ independently at each of the $r-p$ labels after the basis is chosen, not assuming independence of scalar equations at the same label. In the sequential inequality A2 one may therefore replace the two terms $(r-p)\max(1,\ell)+rd$ by
$$
 pd+(r-p)\max\{\max(1,\ell)+d,\,2w+j-2k\}.
$$
The basis count is unchanged, and the maximum, not the sum, of the alternatives is used.

## A left-relation interpolation gap

A left relation is a tuple $\beta_i\in K_i^\perp$ with $\sum z_i\otimes\beta_i=0$ in $C\otimes W^*$. This is exactly the projection of a true tangent dependence: the missing radial terms are uniquely restored by radial independence. Thus $\beta_i\in J_i$ by the lift theorem. Take any $t\le a-1$ with $t(L-t+1)\le E$. Then $q\ge t$, hence $p\le E-t$.

Indeed the underlying pair tangents at $t$ selected labels sum to $A_t\otimes B+A\otimes B_t$, with $A_t,B_t$ the respective spans of the selected first and second marks. Modulo this sum, the $r-t$ unselected radials project to independent tensors, since $r-t\le(a-t)(b-t)$ and the projected pairs are general. Hence the sum meets the radial span exactly in the selected radials. If $q<t$, every selected set of $t$ labelled $\beta_i$ has a relation using any prescribed one of its labels with nonzero coefficient: the others span $Q$ by full spark. Project the lifted relation first modulo $A_t$, then modulo $B_t$ in the analogous calculation. Independence of the selected $y_i$, respectively $x_i$, implies each prescribed pair velocity has first component in $A_t$, second in $B_t$. Intersecting over all these sets containing the label leaves only the two own lines, since $t\le a-1$ and the marks are general. This would make its $\beta_i$ zero.

## The third projected contact cannot be stationary

The generic spaces $(A\otimes y_i+x_i\otimes B)\otimes z_i$ are in direct sum. In fact place $r$ distinct edges on the $a\times b$ grid with row degrees either $\lfloor r/a\rfloor$ or $\lceil r/a\rceil$. Fill the successive rows by consecutive columns in one global cyclic list, so every column degree is at most $\lceil r/b\rceil$. Take $x_i,y_i$ corresponding coordinate vectors, $z_i$ full spark. Each cell sees at most
$$
 \lceil r/a\rceil+\lceil r/b\rceil
 =\lceil bc/(L+c)\rceil+\lceil ac/(L+c)\rceil
 \le\lceil (a+b)c/(L+c)\rceil+1\le c
$$
independent third vectors, since $(c-1)(c-2)\ge a+b$. This proves the generic directness by a nonzero minor. The proof works for any stationary axis of dimension $n$ satisfying $(n-1)(n-2)\ge$ the sum of the other two dimensions.

The true tangent dependence space of dimension $\nu'$ therefore injects into the tuple of third velocities modulo the lines $\langle z_i\rangle$: if all these velocities are projectively zero, the contributions all lie in the direct sum just proved, and each individual tangent contribution is zero. In the projective pair/affine third charts used by the lift paper the parametrization of each individual tangent space is injective. Each such dependence lies in the fixed-$T$ contact tangent space at every label by the lift equation $D_i\eta_i=0,\ H_{F_i}(\eta_i,\cdot)+D_i^*Tv_i=0$. Its third projection modulo the radial line has dimension $c-p+\rho-1$: the previous contact projection computation is an equality for the whole linearized system, because precisely these displayed equations define the fixed-$T$ tangent space. Thus
$$
 \nu+\sigma\le r(c-p+\rho-1).
$$
In particular if $p=c$ then $\rho\ge2$, and $2s\ge c-L+j+2$ since $\lambda\le L-2k$. This excludes $p=c,\ s=1,\ c>L$ for every rank, and at $p=c=L,\ s=1$ forces $j=0,\ \rho=2,\ \lambda=L-2k,\ m=1$.

## Left variations and saturation

Let $u=\dim(Q_i\cap J_i)$, $n_0=p$ if $p=c$ and $n_0=p-s$ otherwise. Then
$$
 r(s'-u)\le n_0\big[\delta-(L-w-s')\big]. \tag{V}
$$
To prove this, prescribe arbitrary variations $\dot\beta_i\in Q_i$ and vary $\beta_i$ linearly there with $Q$ fixed. These are actual left relations for a local variation of $\Gamma$: choose $h$ independent rows of $\Gamma$ with a fixed change of basis putting a generator of the labelled $\beta$ row code in the first $q$ rows, and vary just those rows accordingly. One may use a local chart for the row space, or restore the original fixed change of basis. The known left relation constraints hold exactly as the new labelled rows still belong to $K_i^\perp$. Keep pairs fixed. Extend the original right $F$ by a local right-kernel section, using constant rank. The first-derivative orthogonality then gives $P(\epsilon)\subseteq Q^\perp$ throughout. Use one fixed choice of these sections so the resulting $U=\dot P$ depends linearly on the prescribed infinitesimal variations.

Each $U(F_i)$ belongs to $(K_i\cap Q^\perp+P)/P$, a space of dimension $E-L-q+s'-s=\delta-(L-w-s')$. The moving-span injection of the contact paper gives the bound on the image of the map to $U$ using $n_0$ labels. In its kernel, $P$ and $B_i$ are stationary to first order, and $\dot F_i\in P_i$. Differentiate $H_{F_i}(\beta_i,B_i)=0$ via the tangent identification of $K_i^\perp$ with the pair tangent. The term involving $\dot F_i$ vanishes by the common radical, so $\dot\beta_i\in J_i$. Counting proves (V).

In particular $\delta=0$ implies $Q_i=B_i=J_i$ and $j=0$. Also the alternating-form map in the higher-rank manuscript then has rank exactly $\nu+hp-rs$, necessarily even: $W/P\to Q^*$ is an isomorphism, and the lifts used in the alternating-form definition exhaust the moving-span space. More generally if $\delta=L-w-s'$ then $Q_i\subseteq J_i$.

## Shadow improvements

Let $S_J=\sum J_i\subset (W/P)^*$. Even for $p=c$, the radial span in the local shadow paper has dimension at least $r+\dim S_J$. We have
$$
 \dim S_J\ \ge\ \max\Big\{q,\,
 \big\lceil(rm-\nu-\sigma)/p\big\rceil,\,
 m+(a-1-k)(b-1-k)+j\mathbf 1_{s\ge2}\Big\}
 \qquad (p=c).
$$
Indeed $\beta_i\in J_i$, and the second bound follows from the exact contact identity. For the third, write $D=S_J^\perp\subset W/P$. Every map $P\to D$ lies in $\mathcal U_J$. Thus $D$ is contained in the possible values of $U(F_i)$, giving $\dim D\le d_k-s+j$ by the contact movement estimate. If $s\ge2$, fix a $G\in P_i$ independent of $F_i$ and any $u_0\in D$. Take $U:P\to D$ zero at $F_i$ and mapping $G$ to $u_0$. The contact realization of $U$ can be taken with the pair stationary at $i$, so differentiating the extension of $G$ gives $u_0$ annihilating $B_i$. Consequently $S_J=\sum B_i$ in this case and $\dim D\le d_k-s$. Substitute $d_k=E-L-(a-1-k)(b-1-k)$.

Let $n=ab-p$ if $p<c$, or take $r$ plus the maximum just displayed for $p=c$. The local shadow inequality can be sharpened to
$$
 \nu+r(2w+j)+(s-1)n+g_{\rho-s+1}(n)\le p(ab-p+c).
$$
Within one label of the fixed-$T$ fiber the $G=Tz$ variation for fixed pair runs over an open subset of the moving $s$-plane $P_i$. The projection onto its pair image has constant rank locally, and one can use the pair image as a smooth local base. Equivalently use the constant-rank theorem on the fixed-$T$ fiber; the vertical fibers are open subsets of the linear preimages of $P_i$ with constant dimension. Choose a moving frame $G_1,\ldots,G_s$ whose first $s$ coordinates form the identity matrix and with $G_1=F_i$ at the center. The remaining coordinate ratios of $G_1$ have differential rank $\rho-s$ on this base since the first $s$ coordinates account exactly for the vertical rank. After quotienting radials by the preceding labels as in the original proof, write the radial coordinate germ space as $V$, $\dim V=n_i$. Regard coordinates of $G\otimes R$ as functions linear in the $s$ frame coefficients of $G$, that is, as vector-valued germs on the base. They include $e_j V$ for every $j\le s$. Projection to the first component has the original shadow estimate using the $\rho-s$ independent coordinates of $G_1$, while the kernel already contains $\oplus_{j=2}^s e_jV$. Grouping leading monomials across labels and unused coordinates exactly as in the local shadow paper proves the bound. In particular using just $sn$ and $n\ge r+q$ yields
$$
 \nu+rj+w(2r-ab+p)\le cp+s\delta .
$$

These refinements do not rule out all generic defects; none is a claim of a complete proof of H3.
