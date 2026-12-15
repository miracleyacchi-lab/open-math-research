# Generic pinning without an independent internal first basis

This supplements the radial-only period extension. It is a local algebraic lemma and a conditional extension theorem, not a base construction for arbitrary dimensions.

Let $A$ have dimension $a\ge2s+1$. Fix finitely many disjoint groups of $s$ first-label variables $x_{i,h}\in A$ (owner index $i$) and exception variables $X_j\in A$. Fix nonempty exception supports $N_j$ and one matching $j\mapsto\operatorname{pin}(j)\in N_j$ with distinct pinned owners. Put
\[
 q_i=\#\{j:i\in N_j,\ i\ne\operatorname{pin}(j)\},\quad
 q_{\max}=\max_i q_i,\quad e=\sum_i q_i,\quad g=a-s.
\]
Suppose
\[
 |N_j|\le s+1,\qquad |N_j|\le s+2-q_{\max},\qquad
 q_{\max}\le g-1,\quad e\le(s+1)(g-1).
\tag{P}
\]
For example, exception support size at most seven and owner degree at most four meet the first three inequalities for $s\ge10$ and $a\ge2s+1$.

**Generic pinning lemma.** On a nonempty Zariski open of the first-label parameter space there exists an $(s+1)$-plane $P\subset A^*$ such that every $P\cap U_i^\perp$ is a line ($U_i=\langle x_{i,h}\rangle_{h=1}^s$) and evaluation at $X_j$ on that line vanishes for all nonpinned owners in $N_j$ and is nonzero at its pinned owner. For any finite list of matchings satisfying (P), the same first-label data can satisfy them all, using a possibly different plane for each.

## Proof by a surjective normal matrix

Start with a reference splitting $A^*=T\oplus R$, $\dim T=s+1$, $\dim R=g-1$. Choose generic $u_i\in T$ with each set of at most $s+1$ distinct owners independent. Prescribe the restrictions $f_{ih}=x_{i,h}|_T$ to be a basis of $u_i^\perp$. Prescribe $w_j=X_j|_T$ vanishing at all the nonpins of $N_j$ but not at its pin. Such choices give a nonempty open inside the product of annihilator spaces, since any local $|N_j|\le s+1$ owner vectors are independent. Each of those annihilator spaces has dimension at least $s+2-|N_j|\ge q_{\max}$. Thus for each fixed owner the at most $q_i$ nonpin incident forms $w_j$ are generically independent: choose successively outside the span of fewer than $q_{\max}$ forms, and then intersect the finitely many resulting nonempty opens. If $q_{\max}=0$ there are no equations and only the nonzero pin requirements remain.

A varying plane is the graph of $D:T\to R$. Locally choose the kernel line generator $u_i(D)$ using a fixed normalizing linear functional so that it equals $u_i$ at $D=0$. Denote the outside components of the first-label covectors by $F_{ih}=x_{i,h}|_R$ and $W_j=X_j|_R$. At any nonpin incidence, write $w_j=\sum_h c_{jih}f_{ih}$, possible because $w_j(u_i)=0$. Differentiating
\[
 x_{i,h}(u_i(D)+D u_i(D))=0
\]
shows that the normal of the nonpin equation $X_j(u_i(D)+D u_i(D))=0$ is the rank-one tensor
\[
 u_i\otimes\left(W_j-\sum_h c_{jih}F_{ih}\right)\ \in T\otimes R^* .
\]
At each $i$ the coefficient rows $(c_{jih})_h$ are independent by the choice of $w_j$. Thus the second factor of every such normal can be prescribed arbitrarily and independently by a choice of the $F_{ih}$, e.g. after fixing all $W_j$ to zero.

Color the nonpin incidences with $\dim R=g-1$ colors so that each owner's colors are distinct and each color is used at most $s+1$ times. This is possible by (P): process each owner and give its incidences distinct lowest-loaded colors, preserving a load difference at most one. Prescribe the second factor of a normal to be the chosen basis covector of $R^*$ for its color. At any color the first vectors $u_i$ are independent; across colors the $R^*$ slots are independent. Thus the whole nonpin Jacobian in $D$ is surjective.

The implicit function theorem now shows that the projection from these incidence data $(\{x_{i,h},X_j\},P)$ to the first labels contains a complex analytic neighborhood of the constructed point. The rank and nonzero conditions were open there. The image is constructible, hence its Zariski density implies it contains a nonempty Zariski open. Intersecting these opens gives the simultaneous conclusion for the finite list of matchings. This proves the lemma without assuming the internal first vectors jointly independent or using a dimension count without a witnessed normal rank.

## Consequence for radial extension

Suppose a perfect negative format at a base has a full primitive witness with $k$ owners, $p$ exceptions, and $r_0=sk+p$ internal labels. Its prescribed ordinary routing is genuine and its exception supports can be augmented to admit balanced pinning matchings satisfying (P). In the notation $g=a-s$, the exact radial-only construction of RADIAL-EXTENSION gives a full primitive witness after each added block of $k$ second coordinates and $kg-p$ exterior labels. The first-label data can now be chosen generic in the intersection of the base rank open and all matching pinning opens; independence of the $r_0$ internal first vectors is no longer needed. Over each added axis put a basis of the corresponding $P^\perp$ as core exterior radials and the shared generic $x_*$ with Vandermonde second vectors as surplus, exactly as there. All planes and the shared $x_*$ can be chosen once and repeated for further added blocks. The finite-intersection gluing across actual components is unchanged.

To turn this into a format theorem one still needs actual parameters with $c$ a multiple of $k$, the corresponding integer critical $r$, and a verified base of the prescribed shape. For the coprime ratio $p/k$ put $d=r_0/\gcd(a,r_0)$; advancing $b$ by $dk$ preserves the integer perfect arithmetic and adds $d(kg-p)$ exterior labels to each primitive component, so $d$ blocks can be appended at once. This period mechanism does not settle the existence of the required base in an arbitrary residue class.
