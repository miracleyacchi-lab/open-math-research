# Arbitrary first two factor sizes: a perfect all-rank family by true second-order row relay

Status: proposed complete characteristic-zero mathematical proof, for independent audit. No Lean verification or literature priority claim. The initial (3,3,b,2b+6) GF(1009) b=2,3 seed checks motivated the construction and are retained as diagnostics; the general proof below does not need finite seed amplification.

## Theorem and exact scope

Let a,d,b be integers with a≥2,d≥2,b≥2 and d≥a−1. Define
\[
 p=a-1,\quad K=(a-1)(d+a-3),\qquad c=(a-1)b+K=p(b+d+a-3).
\]
For the Segre of vector-space format (d,a,b,c), the secant rank
\[
 r=d(a-1)b
\]
is perfect, and its general affine tangent spaces span the ambient. Thus **every secant rank has its expected dimension**. In particular, choosing d≥a incurs no restriction among the first two factor sizes after sorting/transposition. The least vector dimension may grow arbitrarily (take d≥a and b≥a). For a=d=3 this gives c=2b+6, r=6b, arbitrary b≥2. For a=2 it includes the familiar perfect boundary c=b+d−1, obtained without second-order relations. We make no claim for nonmatching c, or for the d<a−1 orientation with no transposition taken.

The affine ambient N=dabc and tangent dimension S=d+a+b+c−3 satisfy
\[
 S=a(b+d+a-3),\qquad rS=dabc=N
\]
exactly. Hence it suffices to give a full-rank tangent matrix at r; smaller ranks inherit independence of subsets, and larger ranks fullness. As always Terracini and the nonzero maximal minor imply the generic secant statement. There is no exception arithmetic needed inside this exact format family if the proof passes audit; it neither asserts nor modifies the known exceptions in other formats (e.g. the two-binary equal-width exceptional rank lies at different c).

## 1. Point parameters: row hyperplanes, common external H, derangement B motion

Work over an algebraically closed field of characteristic zero, with four vector spaces D,A,B,C of dimensions d,a,b,c. Write \(D=\langle E_c:1\le c\le d\rangle\), \(B=\langle e_i:1\le i\le b\rangle\), and
\[
 C=U\oplus H,\quad U=\langle f_{i,r}:1\le i\le b,\ 1\le r\le p\rangle,\quad \dim H=K .
\]
The italic c above in a subscript denotes a D-cell index, not the dimension of C. There are p=a−1 marks in each B-row i of each D-cell c. Choose independent A-vectors \(u^c_{i,1},\ldots,u^c_{i,p}\) spanning an A-hyperplane \(P_i^c\), with nonzero normal linear form \(\pi_i^c\). Choose independent parameters \(h^c_{i,r}\in H\) and let
\[
 w^c_{i,r}=f_{i,r}+h^c_{i,r}.
\]
All f_{i,r} are the same physical U-basis across the D-cells, and all the h lie in the SAME physical H space. Choose a derangement \(\sigma\) on the b B-indices (e.g. the cyclic permutation through all b), and pairwise distinct B motion scalars \(\beta_c\) for the d cells. All marks in cell c, row i use the same actual B-frame vector
\[
 B_i^c(\tau)=e_i+\tau\beta_c e_{\sigma(i)}.
\]
Choose a directed graph on the d cells with no self edges, indegree=outdegree=a−2, e.g. send each cell to its next a−2 cyclic successors. This is possible because a−2≤d−1. Each point's D-motion vector \(V^c_{i,r}\) is supported only on its cell's outgoing directions, with all outgoing scalar coefficients free:
\[
 D^c_{i,r}(\tau)=E_c+\tau V^c_{i,r},\quad
 V^c_{i,r}=\sum_{d'\in\mathrm{Out}(c)} v^{c\to d'}_{i,r} E_{d'}.
\]
The actual r=d p b points are
\[
 D^c_{i,r}(\tau)\otimes u^c_{i,r}\otimes B_i^c(\tau)\otimes w^c_{i,r}.
\]
We will choose all parameters from finite intersections of nonempty polynomial opens. No extra axes or merged factors are used.

### A-vector open conditions

Use the independent A-mark parameters to impose simultaneously:
1. the p marks of each row/cell are independent;
2. each mark of a row i in cell c is outside every other row j≠i hyperplane \(P_j^c\) of its own cell;
3. for every pair of distinct cells c,d′ and row i, every \(u^c_{i,r}\) is outside the receiver hyperplane \(P_i^{d'}\);
4. for each directed edge c→d′, row i, r≠s among local marks, and j=σ(i),
\[
 \kappa_{i,r,s}^{c,d'}:=
 \pi_j^{d'}\left(u^c_{i,s}-\theta_{i,r,s}^{c,d'}u^c_{i,r}\right)\ne0,
 \quad
 \theta_{i,r,s}^{c,d'}=
     \pi_i^{d'}(u^c_{i,s})/\pi_i^{d'}(u^c_{i,r}).
 \tag{A}
\]
In particular \(\theta\) is defined by condition 3. These conditions exist: taking hyperplane normals via their exterior minors, each is a polynomial nonvanishing after clearing a denominator already required nonzero. Conditions 1–3 are certainly nonzero polynomials on the independent mark coordinates (a given independent frame and an outsider can be chosen explicitly). For condition 4, choose the source pair independent, choose the receiver row-i hyperplane with normal nonzero on both, then \(u_s-\theta u_r\) is a nonzero vector; choose the receiver row-j hyperplane avoiding it. This is possible since c≠d′ and j≠i, so these recipient row parameters are independent of each other and of the source pair. Thus each required minor or numerator is nonidentically zero on the irreducible affine parameter space. The finite product is nonzero, so all conditions hold simultaneously on a nonempty open; there is no need to choose each row separately after imposing other incompatible equalities.

## 2. Central core and exterior quotient: exact ranks, actual H directions

At τ=0 split the ambient into the d D-blocks. Write \(W=A\otimes B\). In cell c the ordinary W marks \(q^c_{i,r}=u^c_{i,r}\otimes e_i\) are independent and span \(P^c=\bigoplus_i P_i^c\otimes e_i\), of dimension p b. The C marks are independent because their f projections are the U-basis, and span \(W_C^c\), a graph U→H of dimension p b. The core tangent (A,B,C replacements) span in this D-block is exactly
\[
 P^c\otimes C+W\otimes W_C^c.
\]
Indeed the C-axis replacements supply \(P^c\otimes C\); for every q_{i,r}, \(T_{q_{i,r}}+P^c=W\), because at its own row its A tangent gives all A, and at any other row j the B tangent gives its A vector outside P_j^c by condition 2, completing the hyperplane. Conversely every core column lies in the displayed sum. The quotient is
\[
 (W/P^c)\otimes (C/W_C^c)\ \simeq\ \bigoplus_i H.
\]
Here one may identify the i-th W quotient coordinate with \(\pi_i^c\), and \(C/W_C^c\simeq H\) by sending \(f_{i,r}\) to \(-h^c_{i,r}\), H identically. This identification is receiver-specific but uses the SAME original H^ coordinates.

The exterior columns here are the D-replacements of points from each other cell e≠c into direction E_c. At row i, their images are \(\pi_i^c(u^e_{i,r}) (h^e_{i,r}-h^c_{i,r})\), with the scalars nonzero by condition 3. Consequently the further quotient giving the actual central cokernel is, for each receiver c and row i,
\[
 \mathcal Q_{c,i}= H /\langle h^e_{i,r}-h^c_{i,r}:e\ne c,\ 1\le r\le p\rangle.
 \tag{Q}
\]

We choose H marks to satisfy the following stronger single family of rank conditions. For each receiver d′ and row j, put i=σ^{-1}(j), and impose that the following actual vectors form a basis of H:
\[
 \begin{split}
 & h^e_{j,r}-h^{d'}_{j,r}\qquad(e\ne d',\ 1\le r\le p),\\
 & h^c_{i,r}-h^{d'}_{i,r}\qquad(c\in\mathrm{In}(d'),\ 1\le r\le p).
 \end{split}\tag{H}
\]
The number is \((d-1)p+(a-2)p=p(d+a-3)=K\). Each basis condition is a nonzero polynomial determinant on the SAME physical H mark parameters: for that one condition, set the receiver baseline marks on rows i and j to zero and assign basis vectors independently to the indicated distinct source-cell marks. The two rows i and j are distinct, so the assignments do not conflict. This proves each determinant is nonzero as a polynomial; choose all H variables generically to satisfy their finite product. This is not an assumption of independent duplicate copies of the H marks for different receiver conditions.

In particular all actual exterior columns in each cell are independent modulo its core span, by the first list. In (Q) every row quotient has dimension \((a-2)p\), and the images of the second list in (H) are a basis of \(\mathcal Q_{d',\sigma(i)}\). The central global cokernel is the direct sum of these \(d b\) quotients; sharing H does not identify them because the D and B coordinates separate the summands. Its dimension is \(d b p(a-2)\).

For a=2 there are zero such quotients and the central span is already full; the proof is finished in that case. Henceforth a≥3.

## 3. Exact whole central kernel and the first-order obstruction

In each cell the C-replacement columns \(q_{i,r}\otimes C\) are independent. Modulo them, each A/B-core tangent contributes separately on the independent C vectors \(w_{i,r}\). The intersection of the affine two-factor tangent \(T_{q_{i,r}}\) with \(P^c\) is exactly \(P_i^c\otimes e_i\) (dimension p): at every row j≠i the A-direction of its B tangent is outside \(P_j^c\) by condition 2, while at own row full A is allowed. Remove the own radial q_{i,r}, which is already represented in its C-columns. Thus each point has exactly p−1=a−2 independent core-kernel relations, indexed by s≠r among its same row marks. They are the A-replacement by \(u_{i,s}\) at point r minus the C-replacement by \(w_{i,r}\) at point s, both at τ=0. No other relations occur in the core (modulo C and own radial, the w_{i,r} are independent). Since all exterior columns are independent modulo the core in each cell, there are no central mixed/exterior kernel relations, and the global kernel in any minimal affine tangent-column basis has exactly these \(d b p(a-2)\) relations, a basis.

The same-row kernel explains why simple first-order D-motion cannot generalize the prior A-dimension-two proof: in any other receiver the W/P coordinate for row i has dimension one, and the q_{i,s}⊗w_{i,r} first-order transfer is proportional there to the already present exterior q_{i,r}⊗w_{i,r}. The source-cell C directions w also vanish in its own core quotient. The following explicit correction resolves exactly this obstruction at second order, without using uncertain per-block inverses or a finite-seed extrapolation.

## 4. True second-order corrected physical tangent relations

Fix cell c, row i, two distinct marks r,s. Suppress i where convenient. Write j=σ(i). At actual τ, use the analytic tangent-column combination
\[
 R(\tau)=
 D_r^c(\tau)\otimes u_s^c\otimes B_i^c(\tau)\otimes w_r^c
 -D_s^c(\tau)\otimes u_s^c\otimes B_i^c(\tau)\otimes w_r^c .
\]
The first is the actual A-replacement at point r and the second is the actual C-replacement at point s. Their C/B and other factors are exactly as stated; in particular B_i^c is common to those two marks. Thus
\[
 R(\tau)=\tau\sum_{d'\in{\rm Out}(c)}\Delta_d E_d\otimes u_s^c\otimes(e_i+\tau\beta_c e_j)\otimes w_r^c,\quad
 \Delta_d=v_{i,r}^{c\to d}-v_{i,s}^{c\to d}.
\]
The leading first-order column has vanishing central cokernel as discussed. For a receiving d in this sum decompose uniquely (condition 3)
\[
 u_s^c=\theta u_r^c+\sum_{u=1}^p \eta_u u^d_{i,u},
 \qquad \theta=\pi_i^d(u_s^c)/\pi_i^d(u_r^c).
\]
At all τ, form the actual correction combination
\[
 Q_d(\tau)=\theta\, E_d\otimes u_r^c\otimes B_i^c(\tau)\otimes w_r^c
       +\sum_u\eta_u D_{i,u}^d(\tau)\otimes u^d_{i,u}
                    \otimes B_i^d(\tau)\otimes w_r^c.
\]
The first term is the actual D-replacement by E_d at source point r, and each summand is the actual C-replacement by the SAME physical \(w_r^c\) at receiving point d,i,u. At τ=0 this is exactly \(E_d\otimes u_s^c\otimes e_i\otimes w_r^c\). Thus
\[
 \widetilde R(\tau)=R(\tau)-\tau\sum_d\Delta_d Q_d(\tau)
\]
has zero coefficients of degree zero and one. Its degree-two coefficient is
\[
 \sum_d \Delta_d\left[
  (\beta_c-\beta_d)E_d\otimes(u_s^c-\theta u_r^c)
       \otimes e_j\otimes w_r^c
  -\sum_u \eta_u V_{i,u}^d\otimes u^d_{i,u}
       \otimes e_i\otimes w_r^c
 \right].\tag{M2}
\]
This follows by expanding exactly the two multilinear products: the source B-axis motion in R and the source/receiver B-axis motions in the correction nearly cancel, leaving the difference \(\beta_c-\beta_d\). The D-motion of the receiving C-replacements gives the second displayed term.

Every part of the second term vanishes modulo the FULL GLOBAL central tangent span. Decompose V into D-blocks E_e. At row i in block e=c, \(w_r^c\in W_C^c\), hence zero modulo the core. In block e≠c, the quotient W/P^e in row i is one-dimensional, and the exterior column from source mark (c,i,r) is present with nonzero scalar \(\pi_i^e(u^c_{i,r})\) by condition 3; it kills the image of \(w_r^c\), regardless of the A-vector \(u^d_{i,u}\) in the second term. Hence no residual same-row or other-cell correction survives. The first term projects in receiver d, row j, to exactly
\[
 \Delta_d(\beta_c-\beta_d)\kappa_{i,r,s}^{c,d}
              [h^c_{i,r}-h^d_{i,r}]\ \in\ \mathcal Q_{d,j}, \tag{T}
\]
where \(\kappa\) is the nonzero scalar in (A); other blocks/rows get zero except the analogous outgoing d terms. This formula uses the genuine global central quotient (Q), not a local fake matrix. In particular the second-order correction has no hidden receiver-to-third-cell transfer: precisely those terms were eliminated above by the actual global exterior radial constraints.

### Relation to the Schur complement

In usual pivot coordinates let J(τ) be a minimal tangent matrix, rank J(0)=N−kappa0 with invertible pivot block. Its central kernel basis consists of the same-row relations above in the tangent-column coordinates (full directional replacements may be expressed in any minimal basis). The first-order induced quotient map on that kernel is zero, by the explicit corrections. For a central relation z, any analytic correction with first coefficient z' satisfying \(J_0z'=-J_1z\) gives the induced second-order column \([J_2z+J_1z']\) in coker J0, unchanged if another z' differs by a central kernel vector because the first-order map is zero. In the pivot inverse choice it is exactly the usual \(J_2-J_1J_0^{-1}J_1\) Schur block on kernel and cokernel. Here \(Q_d(\tau)\) provides specific corrections made from the actual full-point tangent columns, so no unverified locality statement about a numerical pivot inverse is needed. Moving minimal-coordinate representations of the full replacement columns merely changes the analytic relation coefficients and gives the same global quotient via this argument.

## 5. Generic transfer matrices and complete second-order span

For each fixed source cell c, row i, mark r, vary its a−2 partner indices s≠r. In (T) their scalar coefficient matrix from these partners to the a−2 receiving cells d∈Out(c) is
\[
 \left((v_{i,r}^{c\to d}-v_{i,s}^{c\to d})
          (\beta_c-\beta_d)\kappa_{i,r,s}^{c,d}\right)_{d,s}.
\]
The last two factors never vanish by the distinct β choices and (A). This matrix is generically invertible: for this fixed r choose the v_{i,r}^{c→d}=0, and for each d choose the v of its assigned partner s to produce one nonzero diagonal while the other partner v vanish in that receiver direction. This is a nonzero determinant polynomial for each fixed (c,i,r) while all v are free outgoing parameters. A simultaneous open for all these determinants exists by the product argument; we do NOT require that the exhibited diagonal specializing values for different r coincide. Thus for each fixed source mark r the p−1 corrected relations produce separately the single directions \([h^c_{i,r}-h^d_{i,r}]\) in each outgoing receiver quotient \(\mathcal Q_{d,\sigma(i)}\).

Collectively, for each receiver d,row j, since σ is bijective and graph indegree is a−2, these source directions over c∈In(d) and r=1,…,p are exactly the second list of (H). Their classes form a basis of \(\mathcal Q_{d,j}\). These quotients form a global direct sum, so the projected second-order coefficients of the corrected same-row relations span the WHOLE central cokernel. Their number equals its dimension, hence they form a basis. There is no assumption of independence among directions belonging to distinct receivers or rows inside H itself; independence is in the correct physical D,B-split quotient and the actual per-quotient H bases (H).

For the final lifting take N−\(\dim\mathrm{coker}\) actual tangent columns whose limits form a basis of central image. Add the corrected physical combinations \(\tau^{-2}\widetilde R(\tau)\) over K(τ). All these vectors have finite limits at τ=0 (the corrected relation has zero lower terms), and the latter limits project to a basis of the central cokernel by (T). Thus the resulting N vectors are independent at the coefficient limit. A nonzero determinant remains over K(τ), and for generic nonzero τ all these corrected vectors lie in the actual joint tangent span, which is therefore full. This establishes the perfect rank and all ranks as asserted.

## 6. Finite diagnostics and boundary

For a=d=3, c=2b+6 and b=2,3, initial generic off-row B and D motions already exhibited \(\mathrm{rank}\,J_0=168,306\), zero first-order quotient rank, and full second-order Schur ranks 12,18 mod1009. These are retained as reproducible diagnostic seeds. The proof above does not require repeating them or interpolating their generic parameters between blocks: it uses a single global derangement, a regular cell graph, explicit correction columns, and simultaneous nonempty opens for all physical A, H and D parameters. The construction exploits the second-order obstruction rather than assuming it away. It works for arbitrary b including odd b and for arbitrary a,d satisfying the stated inequality. Whenever the first two factor labels are transposed to meet d≥a−1, the required C width changes with the chosen orientation; no exchange is implicit in a statement for a fixed c. Global AOP remains open outside the actual proved gate.
