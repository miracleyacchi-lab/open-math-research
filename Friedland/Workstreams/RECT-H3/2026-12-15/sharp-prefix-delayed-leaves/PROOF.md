# Delayed leaf routing for uneven slices

**Status.** Research manuscript for RECT-H3. This is a partial theorem over the complex numbers, not an assertion for all formats or a formal verification. The new step is a transport with high receivers as leaves. Its determinant argument adapts the [dense unequal transfer proof](https://github.com/miracleyacchi-lab/open-math-research/blob/3aa44b72edcc29a43c2a2d8b4f1658f537179418/Friedland/Workstreams/RECT-H3/2026-12-15/dense-unequal-no-parity/PROOF.md) to three incoming owners. We include the degree and nonvanishing checks.

## Theorem

Let \(4\le a\le b<c<(a-1)(b-1)\), and put
\[
 L=a+b-2,\quad r=\lceil abc/(L+c)\rceil=kc+y,\quad 0\le y<c,\quad
 d=ab-r-kL,\quad S=yL-cd,\quad J=k(k-1).
\]
Suppose
\[
 k\ge7,\quad a\ge2k+3,\quad b\ge4k+4,\quad
 0<y\le c/2,\quad m=c-y\ge32,\quad d>0,
 \qquad J+2k+d-L\ \ge\ S/m. \tag{1}
\]
Then RECT-H3 holds. In particular, when \(S=0\), the final inequality requires only that the anticipated high-slice quotient dimension be nonnegative. No separate condition \(J\ge L\) or denominator bound is imposed.

## 1. Integer routing

Use \(m\) low owners with \(k\) marks and \(y\) high owners with \(k+1\) marks. Each owner has two copies: a donor of ordered crosses and a receiver of the corresponding quotient constraints. Write
\[
 B=L-d,\quad F=J+2k-B,\quad
 \rho=y/m,\quad \tau=\rho B=d+S/m.
\]
We have \(S\ge0\), \(d\le yL/c\le L/2\), \(B\ge L/2>2k\). A low donor has \(J\) columns and a high donor \(J+2k\). The required incoming loads are \(J+d\) at low receivers and \(F\) at high ones. By (1), \(0\le F<J\).

Number the low receivers \(1,\ldots,m\), with cyclic indexing for owner names. Define the periodic bits and delay
\[
 s_i=\lceil i\rho\rceil-\lceil(i-1)\rho\rceil,\qquad
 \ell=\lceil 2k/\tau\rceil-1,\qquad t_i=s_{i-\ell}.
\]
Call a position with \(s_j=1\) a start. At every start \(j\), use one low donor to send \(F\) columns to a separate high receiver and its other \(B-2k\) columns to low receiver \(j\). Each high receiver is a leaf, possibly isolated when \(F=0\). The \(m\) remaining **main** donors, one per position \(i\), are high exactly when \(t_i=1\). Discard a total of \(S\) columns from them by taking outgoing totals
\[
 D_i=J+2k t_i-\lfloor iS/m\rfloor+\lfloor(i-1)S/m\rfloor.
\]
The remaining demand at low receiver \(i\) is \(R_i=J+d-(B-2k)s_i\). We will route only from main position \(i\) to receivers \(i,i+1\), with no wrap edge.

Put
\[
 P_i=B(\lceil i\rho\rceil-i\rho),\qquad
 W_i=\sum_{q=0}^{\ell-1}s_{i-q}.
\]
If \(\ell>0\), then \(d\le\tau<2k\), so \(B=L-d>4k\). Also \(\ell\tau<2k\), hence \(\ell\rho<1/2\); this gives \(W_0=W_m=0\) and \(W_i\in\{0,1\}\). For \(\ell=0\) these conclusions hold by the empty sum convention. Telescoping gives
\[
 \Delta_i=\sum_{v=1}^i(D_v-R_v)=P_i-2kW_i+\{iS/m\}.
\]
If \(W_i=1\), the last start was within the last \(\ell\) positions, so \(P_i\ge B-\ell\tau> B-2k>2k\). In particular \(\Delta_i\ge0\) in all cases. Moreover
\[
 J+2k(t_i+W_i)-P_i\ \ge\ F.
\]
Indeed \(P_i<B\) suffices if \(t_i+W_i>0\). Otherwise there was no start at any of \(i-\ell,\ldots,i\), so \(P_i=P_{i-\ell-1}-(\ell+1)\tau\le B-2k\). Consequently
\[
 D_i-\Delta_i=J+2k(t_i+W_i)-P_i-S/m-\{(i-1)S/m\}>-1
\]
by (1). This is an integer, hence nonnegative. Send \(D_i-\Delta_i\) columns to \(i\) and \(\Delta_i\) to \(i+1\). Both endpoint discrepancies are zero. All incoming loads are correct, and the bipartite support is a forest: a subgraph of a path with pendant paths attached. Omit zero-load edges. At each two-edge main donor designate low receiver \(i\) as left; at a two-edge leaf donor designate its high receiver as left. All left designations are distinct.

## 2. Assigning owners without interference

Write \(P(j)\) for a low owner with cyclic index \(j\bmod m\); these labels are unrelated to the numerical prefix \(P_i\). The starts are \(j_v=1+\lfloor vm/y\rfloor\), \(0\le v<y\), continued by \(j_{v+y}=j_v+m\); denote the high receiver at \(j_v\) by \(H_v\), with labels cyclic modulo \(y\). Take
\[
 g=\begin{cases}14,&\ell\le6,\\ 2,&\ell\ge7.\end{cases}
\]
For \(t_i=0\), use low owner \(P(i-g)\) as main donor at \(i\). At \(i=j_v+\ell\), where \(t_i=1\), use \(P(i-g)\) instead as the leaf donor at \(j_v\); the main donor at \(i\) is \(H_{v-\lfloor y/2\rfloor}\). This uses every donor exactly once, including when a start and its delayed position differ.

On owner labels the directed graph has outdegree at most two and indegree at most three. We check it has no loops, reversed pairs or transitive triangles. Since \(B\ge mL/c\) and \(L\ge6k+5\),
\[
 \ell<2k/\tau \le 2kc/(yL)<(m+y)/(3y).
\]
Low-to-low offsets belong to \(\{g,g+1,g-\ell\}\). If \(\ell\le6\) these lie in \([8,15]\), so no offset is zero, no two sum to zero or another offset modulo \(m\ge32\), and neither \(1\) nor \(-1\) occurs. Otherwise the offsets are \(2,3,2-\ell\), the last at most \(-5\), with \(2(\ell-2)+3<m\). The same exclusions follow by checking the ordinary sums, since no congruence can wrap.

Each high owner \(H_v\) has at most one predecessor, \(P(j_v+\ell-g)\), whose only other possible target is \(P(j_v)\). Its own possible targets are the two consecutive low owners at \(j_{v+\lfloor y/2\rfloor}+\ell\) and the next position. These cannot be adjacent by a low edge of offset \(\pm1\). Neither target equals the predecessor or its other target: for \(y\ge2\) the forward separation \(q=j_{v+\lfloor y/2\rfloor}-j_v\) satisfies
\[
 \lfloor m/3\rfloor\le q\le\lceil m/2\rceil,\quad
 q+g+1<m,\quad q+\ell+1<m,
\]
using \(m\ge32\) and \(\ell<(m+2)/6\). For \(y=1\), \(0<d\le L/c<2\) implies \(d=1\) and \(\tau=(L-1)/(c-1)<2\) since \(a\le b<c\). Thus \(\ell\ge k\) and \(g=2\); both exclusions again follow. This rules out all remaining reversed pairs and transitive triangles, since a high owner cannot be the terminal vertex of such a triangle.

## 3. The tangent transfer determinant

Let the two transverse spaces be \(Y,Z\), of dimensions \(a,b\). At an owner \(i\) put \(K_i=k\) or \(k+1\) marks \((y_{it},z_{it},e_i)\), \(1\le t\le K_i\). Modulo all third-factor arms and the remaining base tangent columns, receiver \(j\) has quotient
\[
 C_j=\frac{(Y/Y_j)\otimes(Z/Z_j)}
 {\langle\bar y_{it}\otimes\bar z_{it}:i\ne j\rangle},
\]
where \(Y_j,Z_j\) are the owner's two local spans. The basis tests below give dimension
\((a-K_j)(b-K_j)-(r-K_j)\), namely \(J+d\) or \(F\).

Perturb \(e_i\) at label \(t\) to \(e_i+\epsilon\sum_j d_{ji,t}e_j\) with nonzero entries allowed only on the assigned graph. For \(t\ne u\), subtract the tangent column varying the first factor at \(u\) towards \(y_{it}\) from the one varying the second factor at \(t\) towards \(z_{iu}\). Their zeroth orders agree. After division by \(\epsilon\) the projection at \(j\) is
\[
 (d_{ji,t}-d_{ji,u})[\bar y_{it}\otimes\bar z_{iu}].
\]
These ordered crosses are genuine column combinations. It suffices to span \(\bigoplus_j C_j\) with the retained crosses.

At a two-neighbor donor put \(d_{\rm left,t}=\delta^{K_i t}\), \(d_{\rm right,t}=\delta^{K_i-t}\). For \(t<u\) the difference of left and right valuations is \(K_i t-K_i+u\), distinct across unordered pairs. Choose distinct constants at a one-neighbor donor. For outgoing total \(D\), retain \(\lceil D/2\rceil\) unordered pairs in increasing cost-difference order, keeping both orientations except for one singleton if \(D\) is odd. In that case place the singleton at the end of the left block or beginning of the right block, whichever has odd load. This is possible because \(D\le K_i(K_i-1)\).

Expand the square projected determinant by receiver groups. The loads of every term are fixed by its vertex sums, since the support is a forest. For minimal valuation the cheaper columns go left. Only when both loads at a donor are odd is there a tied pair of orientations; exactly one of its two orientations goes left. Choose one such assignment. We now force all other minimal assignments to vanish without making the chosen one singular.

## 4. Tie cancellation and simultaneous basis tests

For each tied donor \(i\) with designated left receiver \(j\), write \((T,U)\) for the orientation **not** chosen at \(j\). Match each tie injectively to an owner \(h\) different from and nonadjacent to \(i,j\) in the undirected owner graph. Its degree is at most five, so a tie forbids at most twelve choices. Each owner is forbidden by at most twelve ties because donors and designated receivers each occur at most once. Since \(c\ge32\), a set of at most \(c-12\) ties has enough neighbors and every larger set has all owners as neighbors. Hall's condition holds.

Use two different labels \(t,u\) of \(j\) and a sacrificial label \(v\) of \(h\). Within each owner all roles (split pair, receiver pair, sacrifice) use disjoint labels, requiring at most five. Impose
\[
 y_{hv}=\lambda y_{jt}+\mu y_{iT},\qquad
 z_{hv}=\lambda' z_{ju}+\mu' z_{iU}.
\]
Coefficients are separate for each tie. This is an irreducible parameter family, since all right-hand labels are free. At \(j\) the sacrificial diagonal represents the unwanted cross times \(\mu\mu'\), nonzero as a scalar generically. Thus a wrong choice forces a zero column there.

For each receiver \(r_0\) separately let \(M=a-K_{r_0}\), \(N=b-K_{r_0}\). We must exhibit a basis of the \(M\)-by-\(N\) rectangle consisting of all outside diagonals and the prescribed incoming crosses. There are exactly \(MN\) such elements. Call its at most three incoming donors heavy and the remaining outside owners light. In this receiver's quotient use the following specializations, allowing zero coefficients for the individual nonvanishing tests.

* If \(j=r_0\), project the sacrifice to the wrong \(i\)-cross. This is an additional distinct edge within a heavy rectangle, and \(h\) is light.
* If \(h=r_0\), both \(i,j\) are light. Identify the projected \(Y\)-endpoints of \(jt,iT\) and the projected \(Z\)-endpoints of \(ju,iU\), with opposite coefficients in each equation. This gives two separate two-edge stars. Choose the free local vectors as independent kernel vectors and adjust one external lift on each side to give the remaining kernel basis vector at the sacrifice.
* Otherwise choose the sacrifice to be exactly the \(j\)-cross at \(t,u\) when \(j\) is light, and the \(i\)-cross at \(T,U\) otherwise. In the latter case \(j\) is heavy, so \(i\) is outside and light: \(i=r_0\) would give a reversed pair, \(i\) heavy a transitive triangle.

All other local lifts may be chosen as kernel basis vectors, and the remaining free outside projections are unconstrained. The disjoint labels ensure no further identifications. The resulting graph of pure tensors consists of at most three disjoint heavy rectangles (with selected crosses, diagonals and the possible wrong edge), with at most one fresh leaf on each side per heavy owner when its sacrifice is identified with light endpoints. The remaining components are three-edge paths, two-edge stars and isolated edges. In fact at least
\[
 ck-4(k+1)-3c-2\ge c
\]
edges are isolated: exclude the receiver and up to three heavy owners, charge at most three outside labels per tie and two additional labels for the possible local sacrifice. The inequality follows from \(k\ge7\) and \(c\ge4k+5\).

Color the \(Z\)-vertices by \(N\) basis vectors, each of capacity \(M\), with distinct colors at vertices sharing a \(Y\)-neighbor. Use disjoint palettes for all heavy rectangles: \(N\ge3(k+1)\), and a heavy \(Z\)-vertex has degree at most \(k+2\le M\), including attachments. For the at most three fresh \(Z\)-leaves attached to heavy \(Y\)-vertices, choose mutually distinct colors outside the corresponding owner's palette. Each has at least \(2(k+1)\) options before excluding earlier leaf choices and at most two saturated colors in other rectangles (at most one per other rectangle). For each remaining nontrivial path or star, assign any degree-two \(Z\)-vertex first to a color with at least two vacancies; assign degree-one vertices avoiding a color already used at their neighbor. There are more than \(c\ge\max(M,N)\) vacancies until the isolated edges are reached, so these choices exist. Fill the remaining capacities with isolated edges. Assign distinct \(Y\)-vertices vectors such that any \(M\) are independent, for example a Vandermonde family. Each color now gives a basis of its \(M\)-dimensional column. This proves the required basis test.

The finitely many nonempty open conditions, including \(\mu\mu'\ne0\) and independent local lifts, intersect on the common irreducible family. Consequently precisely the desired minimal assignment survives; its coefficient is a product of nonzero receiver determinants and nonzero scalar leading coefficients, up to sign. This gives surjective transfer. Combining the corresponding divided differences with a base tangent basis gives full rank for some \(\epsilon\ne0\), hence a nonzero \(abc\)-minor of the original tangent matrix. It has degree at most \(2abc\), so interpolation gives fixed factors in \(\{0,\ldots,2abc\}\) before the target tensor is chosen. This proves (1).

## 5. A perfect family beyond the single-shift path

For every integer \(z\ge110\), let
\[
 a=16(z+1),\qquad b=(z-2)(z+7),\qquad c=z(15z-53).
\]
These are strict RECT-H3 formats: \(a\le b<c\) and \((a-1)(b-1)>16z^3>c\). Direct substitution gives
\[
 \begin{aligned}
 L&=z(z+21),& L+c&=16z(z-2),&
 r&=(z+1)(z+7)(15z-53),\\
 S&=0,& k&=z+8,& y/c&=7/z,\\
 d&=7(z+21),& J&=L-6z+56,& F&=3z+219 .
 \end{aligned}
\]
All hypotheses of (1) hold. Thus the family has full tangent span.

For example, on the infinite progression \(z\equiv6\pmod{966}\), the reduced denominators of \(r/a,r/b,r/c\) are \(16,z-2,z\). In fact the first numerator is odd, the second is congruent to \(-69\pmod{z-2}\), and the third is congruent to \(7\pmod z\). Their reduced numerators are respectively \((z+7)(15z-53),(z+1)(15z-53),(z+1)(z+7)\), exceeding \(c,c,b\) respectively. At perfect budget, a disjoint split along any axis of size \(A\) would require exactly \(r/A\) marks per unit width in each block: the necessary bounds \(rw_i+M_i(U+V-2)\ge w_i UV\) for widths \(w_i\), marks \(M_i\), transverse dimensions \(U,V\), sum to equality. Even the smallest positive block therefore exceeds the mark count allowing independence on either transverse factor.

There is a second distinction on this progression. Take the balanced word \(h_i=\lceil iy/c\rceil-\lceil(i-1)y/c\rceil\) with the indicated origin, and any cyclic shift \(g\) of that same donor word, as in the earlier routing. Its prefix excess with \(f=\{iy/c\}>0\) and \(u=\{gy/c\}\) equals \(L(1-f)-2k\mathbf1_{f\le u}\), by summing the two ceiling differences. At a prefix with \(f=1/z\), which exists since \(\gcd(z,7)=1\), this exceeds the available supply at position \(i\) by at least
\[
 L-L/z-2k-(J+2k)=z-109>0 .
\]
Thus no choice of shift can make that particular consecutive-receiver path work. This is not an obstruction to general transfer, as the leaf construction demonstrates.
