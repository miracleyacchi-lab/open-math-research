# Shifted true lower critical rank with multiple shared spare components

Status: mathematical theorem, not Lean. Extends the arbitrary bilateral independent-witness proof (aop-fourfactor-bilateral-all-gap-20270101/PROOF.md) and the audited local Cauchy/Fourier cluster constructions. The actual shifted upper critical rank is NOT proved by this lower theorem. All finite-field tests are diagnostics only.

## The precise lower-rank statement

For vector-space format (2,2,b,b+k), let q≥1, x,y≥1, \(|x-y|\le1\), \(k=x+y+q+1\). The intended rank is \(r=2b+x+y=2b+k-q-1\), not automatically the true critical rank. Put \(n_1=x+1,\ n_2=y+1\). For each n write b=nL+s, 0≤s<n, and let \(\ell_n(s)\) be the residue cost from the Fourier proof:
\(\ell_n(0)=0\); for \(0<s\le p=\lfloor n/2\rfloor\) use \(\min(s,1+2\lceil(p-s)/2\rceil)\); for p<s<n use \(\min(2\lceil(n-s)/2\rceil-1,1+s-p)\).

Define
\[
 T(a,q)=\max\{2\lceil a/q\rceil+1,\ 2\lfloor a/q\rfloor+2\}.
\]
If both group counts satisfy \(L-\ell_n(s)\ge T(n-1,q)\), then r full affine tangents are independent at general points. Thus the r-th secant dimension is exactly \(r(2b+k+1)-1\), and all lower ranks have their expected dimensions. The displayed gate suffices for rS≤N (with S=2b+k+1,N=4b(b+k)); this also follows from the constructed independent columns.

**Application to true shifted floor.** Let \(D=k^2-1\); then \(N/S=2b+k-1-D/S\). If D/S is nonintegral and \(q=1+\lfloor D/S\rfloor\le k-3\), choose balanced x,y with x+y=k−q−1. If the two group gates above hold, the r in this theorem is exactly \(\lfloor N/S\rfloor\), including q≥2 where the true floor is shifted away from 2b+k−2. If D/S is integral, the same statement can be used at q=D/S provided all lower gates hold; no perfect-case generality is asserted. In every case the upper critical rank requires a separate proof (unless the independent rank itself fills the ambient).

## 1. Multiple shared spares in the bilateral parameter space

Use the independent actual point parameter space of the previous bilateral proof: \(D=\langle e_L,e_R\rangle\), A dimension two, B ordinary basis e_i, C=U⊕H, U basis f_i, but now
\[
 H=\langle g_0\rangle\oplus H_L\oplus H_R\oplus Q,\qquad
 \dim H_L=x,\ \dim H_R=y,\ Q=\langle g_1^*,\dots,g_q^*\rangle .
\]
Use independent \(d_i^L\in K^x,d_i^R\in K^y\) and raw \(c_i\in Q\); let \(h_i=g_0+d_i^L+d_i^R+c_i\), viewing the d-vectors in the respective H subspaces. The left ordinary C marks are f_i, right ordinary are f_i+h_i. Star C marks are \(h_l^X=g_l^X+\rho_l^X\) with fixed vectors \(\rho_l^X\in Q\) (arbitrary choices work, e.g. l times the first spare basis). Ordinary W marks, star W marks, independent A slopes s_i,t_i,S_l,T_l, B entries v_l^X(i), D motion rates \(\lambda_i^X\), stationary stars, and independent left/right D motions are exactly as in the prior proof. With x left and y right stars, the total number of points is 2b+x+y.

On the left receiver block, after quotienting by the left-star C span, the projected h_i is \(g_0+d_i^R+c_i^R\), where \(c_i^R=c_i-\sum_l d_{i,l}^L\rho_l^L\). This vector in \(H_R\oplus Q\) can be chosen arbitrarily in a one-side rank witness, since the raw d^R and c are independent. Similarly on the right block the relevant quotient has \(g_0+d_i^L+c_i^L\), \(c_i^L=c_i-\sum_l d_{i,l}^R\rho_l^R\). The exterior ordinary left C vectors project there to its negative, without changing the zero condition or row rank.

As in the previous proof, the central core span in either half is \(P_X\otimes C+W\otimes W_X\); independence of all W and C marks, star kernel bases, and \(T_{q_j}+P_X=W\) follow identically using the regular-cluster Vandermonde witnesses. In the left block, imposing receiver ordinary and receiver-star C spans leaves \(b(y+q+1)\) α-components, receiver-star W constraints have \(x(y+q+1)\) rows (one for each receiver star and quotient C direction), and source ordinary exterior D columns impose b independent affine-vector conditions. After imposing the latter first, parameterize the remaining forms by \(b(y+q)\) coordinates β_i on \(H_R\oplus Q\) using
\[
 \alpha_i(z_0g_0+z')=t_i^{-1}\beta_i(z'-z_0(d_i^R+c_i^R)).
\]
This is the exact same conormal reduction, now with q spare coordinates. Receiver core-star W equations (L), source-star radial (R), and source ordinary and star kernel derivative (2),(3) from the previous proof all hold on these β variables. Their row counts are respectively \(x(y+q+1),\,y,\,by,\,y^2\). It suffices to prove they are jointly independent on each half by separate actual open witness specializations, since that makes exterior columns independent modulo the receiver core and makes source derivative rows injective modulo the central conormal equations.

## 2. One-side witness: keep spare directions untouched by ordinary rows

For the left receiver, use the cluster assembly with n=y+1 groups and at least \(T(y,q)\) regular clusters. Only for this witness, take source t_i clustered, receiver \(s_i=\varepsilon t_i\), and source star slopes T_l distinct nonzero. Let its source ordinary group rates and v_l(i) be the previous Vandermonde data; receiver star v_l(i) on regular groups choose Vandermonde columns of rank x≤y+1. Receiver entries elsewhere arbitrary. Their mark independence follows using at least two regular clusters with distinct ordinary slopes in each group. In every regular cluster of center z give each group the previous base d_G∈H_R (basis g_G or 0); choose the Q-valued spare mark \(c_i^R=A_0(z)+A_G(z)\) with \(A_{y+1}(z)=0\) and freely chosen Q-valued functions A_l at centers. In special nonregular clusters use the previously established positive residue or Fourier local data, embedding their single spare coordinate into the first direction of Q and setting the remaining spare coordinates zero.

The ordinary derivative rows, rescaled by δ / ((1−ε)(t_j−T_l)), decouple by clusters at the finite coefficient limit. In a regular cluster use the new base variables \(U_{i,l}=\beta_i(g_l^R)+\beta_i(A_l(z))\) together with \(\xi_i=\beta_i|_Q\in Q^*\). All ordinary rows are independent on U, with no coefficient on the regular ξ directions: the A_0 offset cancels in each within-cluster difference and A_l differences are absorbed by U. In nonregular clusters the same prior proved row-independence survives by restriction to their base plus first spare coordinates. Thus all ordinary source derivative rows are independent, supported cluster-wise, and vanish on the regular ξ coordinates.

Let \(V_{\rm src}\subset K^{y+1}\) be the source Vandermonde column space on groups (dim y), and \(V_{\rm rec}\) the receiver Vandermonde columns (dim x≤y+1). In the projected regular ξ rows, first specialize receiver star slopes S_l=0 to prove a nonzero minor, then perturb to actual distinct slopes. From β_i(g_l^R)=U_{i,l}−ξ_i(A_l(z)), and \(\beta_i(d_i^R+c_i^R)=U_{i,G}+\xi_i(A_0(z))\), the receiver W rows project to \(V_{\rm rec}\otimes F_A\) where
\[
 F_A=\langle e^*_1,\dots,e^*_q,\ A_0,A_1,\dots,A_y\rangle
\]
as Q-valued temporal functions on the regular centers; the e^*_a denote constant functions with the shared spare basis vectors (not the dual coefficients). Source star kernel derivative rows project to
\(\lambda V_{\rm src}\otimes F_C\) where
\[
 G_l(z)=(\rho_l^R-A_l(z))/(z-T_l),\qquad
 F_C=\langle G_1,\dots,G_y\rangle .
\]
Source star radial rows project individually to \(v_l\otimes B_l\), with \(B_l(z)=(T_l/z-\varepsilon)(\rho_l^R-A_l(z))\). Here \(\lambda=\mathrm{diag}(\lambda_G)\). These equations are the prior bilateral formulas with scalar spare coefficient replaced by actual Q vector; determinant factors and source kernel relations are unchanged.

## 3. Vector-valued temporal polynomial specialization

Distribute the y labels l among q channels with counts \(n_a\) differing by at most one, \(\sum_a n_a=y\). Use the hth label on channel a to set
\[
 G_l(z)=e_a^* z^{2h-1},\qquad A_l(z)=\rho_l^R-(z-T_l)G_l(z),\qquad h=1,\dots,n_a.
\]
Use a least-loaded channel a_0 and set \(A_0(z)=e_{a_0}^* z^{2n_{a_0}+1}\). In each channel, the constant, the unique even leading powers of A_l (up to subtraction of constant vectors and lower odd powers), and the odd powers G_l give all monomials from degree 0 to 2n_a, and the additional A_0 gives one extra degree on a_0. The maximum degree bound is \(\max(2\lceil y/q\rceil,2\lfloor y/q\rfloor+1)\). By the assumed count of ≥T(y,q) centers, evaluation is injective on these channel polynomials. Consequently \(\dim F_A=q+y+1,\ \dim F_C=y,\ F_A\cap F_C=0\) as Q-valued functions.

The radial representative in the temporal quotient by F_A is
\[
 B_l\equiv T_l G_l-T_l^2 e_a^* z^{2h-2}\pmod{F_A}.
\]
If h=1 the latter term is a constant direction and vanishes. If h>1 it is equivalent to \(T_{l'}G_{l'}\) with l′ the preceding label in the same channel, by the definition of A_{l'}. Thus the y radial representatives are triangular independent in F_C, with diagonal T_l nonzero. As before choose distinct nonzero group rates so every source v_l has nonzero image in the one-dimensional quotient \(K^{y+1}/\lambda V_{\rm src}\): the Vandermonde hyperplane normal has nonzero entries and the finitely many rational evaluations in independent λ variables are nonzero functions.

We now have exactly x(y+q+1) independent receiver W rows \(V_{\rm rec}\otimes F_A\) and y² independent source star derivative rows \(\lambda V_{\rm src}\otimes F_C\), in disjoint temporal spaces, plus y source radial rows. In a dependence, quotient first by temporal F_A and then by group \(\lambda V_{\rm src}\); the radial images are independent by the previous paragraph, so their coefficients vanish. The other two row families are independently direct. This proves projected independence on the regular ξ coordinates, hence independence of all augmented rows jointly with ordinary source derivative rows. The finite-minor witness survives nonzero cluster parameter and distinct receiver star slopes, giving a nonempty open on actual ordinary slopes/marks and C parameters. The opposite one-side proof uses x in place of y, its independently chosen group count x+1 and cluster assignment in s_i, and independent quotient data \(d_i^L,c_i^L\). Since \(x,y\) balanced, both receiver group ranks fit (≤ source group count). No common cluster assignment is required.

The two actual nonempty rank-opens intersect in the independent irreducible bilateral parameter space, along with all slope and mark distinctions. In each central block the exterior columns are independent modulo receiver core, by independence of receiver W and source-star radial rows after ordinary exterior conditions. The central kernel consists of the x(b+x) left and y(b+y) right core relations. The derivative map from each source core kernel into the opposite cokernel is injective by augmented-row independence modulo the exact conormal conditions, and the two maps land in opposite D blocks. First-order rank lifting gives full column rank \(rS\), proving the theorem.

## 4. Explicit families genuinely in the shifted critical regime

The exact arithmetic gate can be inspected directly for any k,b. There are also uniform unbounded families with q increasing, without claiming all residues for them.

Take q≥2 and k≥16q² such that k−q−1 is even; choose balanced x=y and let \(m=(k-q+1)/2=x+1=y+1\). For b divisible by m, the residue cost is zero and the lower gate is \(b\ge b_0=m T(m-1,q)\). Since \(T(m-1,q)\le2(m-1)/q+3\) and m≤k/2, we have \(b_0\le k^2/(2q)+3k/2\). The nonempty open interval
\[
 A=\tfrac12\bigl((k^2-1)/q-k-1\bigr)<b<
 B=\tfrac12\bigl((k^2-1)/(q-1)-k-1\bigr)
\]
gives \(q-1<D/S<q\), hence q=1+floor(D/S) is exactly the genuine shift count for the lower integer. A multiple of m at or above \(b_0\) and strictly above A exists strictly below B: choose the least such multiple, which is at most \(\max(b_0,A+1)+m\le k^2/(2q)+2k+1\). But
\[
 B-\bigl(k^2/(2q)+2k+1\bigr)
 = k^2/(2q(q-1))-(5k+3)/2-1/(2(q-1))>0
\]
under k≥16q² and q≥2. These b also exceed k. Thus arbitrarily large k and even q growing up to a constant times sqrt(k) admit infinitely many genuine shifted lower-critical families; the theorem covers their full subcritical rank range. The interval bound is an existence statement with a concrete integer choice, not a claim about the neighboring upper rank. The open interval excludes the perfect arithmetic seams.

This is meaningful progress in the region \(k^2-1>S\), where \(2b+k-1\) is no longer the true upper critical rank and previous near-diagonal two-critical classification does not apply. Closing the shifted true upper ranks is the remaining distinct obligation in these families, along with the rest of AOP. No Lean verification is claimed.
