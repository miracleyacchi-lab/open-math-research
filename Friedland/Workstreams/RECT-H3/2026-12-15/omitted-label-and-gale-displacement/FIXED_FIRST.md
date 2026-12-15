# Simultaneous first-slice kernel tests

**M.** Use a generic point of the hypothetical defect bundle over complex configurations, with the conventions of CONTACT_PLANES and uniform-high-rank-contact. This note gives necessary conditions, not a closure of small deficits. Put $A=a-1$, $B=b-1$, $d=E-L$. Use $R_i=x_i\otimes y_i$ and $\mathcal R=\sum_i\mathbb C R_i$. Write $T$ also for the trilinear conormal and let
$$
 M(x)=T(x,-,-),\quad f=\operatorname{rank} M(x_i),\quad
 F=\max_x\operatorname{rank}M(x),\quad
 Y_i=\ker_{\rm left}M(x_i),\quad Z_i=\ker_{\rm right}M(x_i).
$$
Put $Q_i=T(Z_i)\subseteq P$ (not the left Gale space), $q=p-f$, $X_i=\pi_1J_i\subseteq \mathbb C^a/\langle x_i\rangle$, $n=\dim X_i$. Here $f$ is a matrix rank, not the layer function. All labelled ranks are uniform by symmetry. We have $y_i\in Y_i$, $z_i\in Z_i$, $\dim Q_i=q$, $P_i\subseteq Q_i$ and $0\le q-s=w-f\le A$ (impose the remaining first-factor equations at $y_i$). Projecting $J_i$ to the first velocity leaves a pure second kernel in $Y_i/\langle y_i\rangle$, so $m-n\le B-f$.

## Exact fixed-first radial intersection, even at $p=c$

With $\mathcal U=\sum_i x_i\otimes Y_i\otimes Z_i$,
$$
 \mathcal U\cap(\mathcal R\otimes\mathbb C^c)
 =\bigoplus_i R_i\otimes Z_i.
$$
Indeed vary the second and third labels arbitrarily with all first marks fixed and extend $T$ in the generic kernel bundle. Each $M(x_i)$ has constant rank on the open, so its derivative annihilates $Y_i\times Z_i$ (differentiate the zero Schur complement at a rank pivot). Thus $\dot T$ annihilates $\mathcal U$. If $\sum_i R_i\otimes v_i\in\mathcal U$, differentiate $T(x_i,y_i,v_i)=0$ with the $v_i$ fixed and sum. One gets $\sum_i T(x_i,\dot y_i,v_i)=0$ for all independent second velocities, hence $v_i\in Z_i$ individually. Radial independence gives the stated direct sum. The reverse inclusion is immediate. The same identity holds with third space replaced by $P$ and $Z_i$ by $Q_i$: take a single linear right inverse of $T:\mathbb C^c\to P$, which sends every $Q_i$ into $Z_i$.

## Two Grassmann inequalities

Every $G\in Q_i$ annihilates $X_i\otimes Y_i$. Indeed each first velocity in $X_i$ is realized on the fixed-$T$ fiber by the common-contact lift and constant rank theorem in uniform-high-rank-contact/PROOF.md. Along this arc the rank of $M(x_i)$ is constant; the same Schur complement differentiation gives $T(\dot x_i,Y_i,Z_i)=0$. This statement uses the entire left kernel, not just the pure second velocities inside $J_i$.

Consequently, for $0\le d\le L-2$,
$$
 s\{n(B-f)-d+s\}\le n(A-n)+(B-f)f. \tag{1}
$$
If also $d\le b-2$ then
$$
 q\{n(b-f)-(d+A)+q\}\le n(A-n)+(B-f)f. \tag{2}
$$

Here is the genericity justification. In sizes $u,v$ a span of $uv-D$ generic rank-one products is a general codimension-$D$ plane if $0\le D\le u+v-2$. Indeed these products are independent, and modulo the tangent at any one of them the other $uv-D-1$ products span the $(u-1)(v-1)$ quotient: they project to generic rank-one products and there are enough by the bound on $D$. Thus each tangent surjects onto the quotient by the span, simultaneously on a nonempty open. Moving the independent basis products separately gives the full Grassmannian differential, proving dominance.

Condition on the own pair. In the two own quotients of dimensions $A,B$, $K_i$ is therefore a general $d$-plane, by the $r-1=AB-d$ projected old products. In the first quotient alone of sizes $A,b$, the forms of $W$ killing $x_i$ separately likewise form a general $(d+A)$-plane when $d+A\le A+b-2$. For a general $D$-plane in a vector space, requiring an intersection of dimension at least $e$ with a fixed codimension-$h$ subspace costs at least $e(h-D+e)$ dimensions: choose an $e$-plane in the fixed subspace then a $D$-plane through it. This bound remains valid when the right side is negative. In the first test use $P_i$, $e=s$, $h=n(B-f)$ on $X_i\otimes(Y_i/\langle y_i\rangle)$. In the second use $Q_i$, $e=q$, $h=n(b-f)$ on $X_i\otimes Y_i$. In either case the moving planes cost at most $n(A-n)+(B-f)f$, since $Y_i$ must contain the fixed $y_i$. This proves both inequalities without assuming independent general positions for the unknown contact planes.

## Simultaneous rank-drop bound

Finally
$$
 \lfloor r^{1/A}\rfloor(F-f)\le F. \tag{3}
$$
A nonzero maximal $F$-minor of the linear pencil has degree $F$ and vanishes to order at least $F-f$ at every first mark, by expansion at that mark. For $D_0=\lfloor r^{1/A}\rfloor$ generic first marks in number $D_0^A$ impose at least the multiplicity constraints of an affine $D_0$-by-$\cdots$-by-$D_0$ grid, by the rank of the jet evaluation matrix. A nonzero polynomial of degree $k$ on $A$ variables has summed multiplicities on the grid at most $kD_0^{A-1}$. For the induction write its last-variable degree as $l$ and leading coefficient as $g$. At each base-grid point take a derivative of order $\operatorname{mult}(g)$ in base variables keeping the top coefficient nonzero there. The resulting one-variable polynomial has total multiplicity at most $l$, so before differentiation the sum on that line was at most $l+D_0\operatorname{mult}(g)$. Apply induction to $g$ of degree at most $k-l$; the one-variable base is root counting. This proves (3), by excluding a nonzero polynomial at the grid and thus at general marks whenever the inequality fails. The finite ranks $f,F$ may be handled simultaneously.

**O.** These inequalities alone do not exclude all noncontained ranks, even when $a=5,6$ or $E<2L$. No claim of full tangent rank or an integer witness is inferred from them.
