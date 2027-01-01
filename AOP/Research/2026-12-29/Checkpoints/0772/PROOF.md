# Bilateral star splitting for all growing gaps: independent one-side witnesses

Mathematical supplement to aop-fourfactor-bilateral-even-gap-20270101/PROOF.md and its independently derived cluster/Fourier dependencies. No Lean claim. This removes the even-k restriction by using independent actual parameter spaces, not by identifying the unequal half-star sets.

## Theorem

Let k≥4, set \(x=\lfloor(k-2)/2\rfloor,\ y=\lceil(k-2)/2\rceil\), so x+y=k−2 and x,y differ by at most one. For each integer n define the residue cost \(\ell_n(s)\) exactly as in the Fourier-assembly proof (zero for s=0, and the given minimum of positive / negative and half-cluster routes for \(0<s<n\)). Suppose that for BOTH \(n=x+1\) and \(n=y+1\), on writing \(b=nL+s,\ 0\le s<n\), we have \(L-\ell_n(s)\ge2n\). Then format (2,2,b,b+k) has expected dimensions at all secant ranks. In particular, for every k≥4, with \(M=\lceil k/2\rceil\),
\[
 b\ge M\bigl(2M+\lfloor M/4\rfloor+1\bigr)
\]
suffices with no divisibility restriction, since the two group counts are ≤M. When b is divisible by both group counts, b≥2M² suffices. Under these gates b≥2M² so \(k^2-1<2b+k+1\); the true adjacent critical ranks are \(r_+=2b+k-1\) and \(r_-=2b+k-2=2b+x+y\). The upper proof for every residue applies at r_+. We prove r_- independent tangents.

## A parameter space with different slope and cluster choices

Use D,A,B,C as before, with C=U⊕H, f_i the basis of U, and
\[
 H=\langle g_0,g_*\rangle\oplus H_L\oplus H_R,
 \quad \dim H_L=x,\quad \dim H_R=y.
\]
Write bases \(g^L_l,\ 1\le l\le x\) and \(g^R_l,\ 1\le l\le y\). Use x left stars with C mark \(h_l^L=g^L_l+l g_*\), and y right stars with C mark \(h_l^R=g^R_l+l g_*\). Choose independent ordinary vectors \(d_i^L\in K^x,d_i^R\in K^y\) and spare scalar \(c_i\). Put
\[
 h_i=g_0+\sum_l d_{i,l}^L g_l^L+\sum_l d_{i,l}^R g_l^R+c_i g_*.
\]
Ordinary left/right points have C marks f_i and f_i+h_i, respectively, and W marks \((1,s_i)\otimes e_i\) and \((1,t_i)\otimes e_i\). The slopes \(s_i\) and \(t_i\) here are INDEPENDENT parameters, as are the left/right star slopes \(S_l,T_l\), their group-free B entries \(v_l^L(i),v_l^R(i)\), and ordinary D motion rates \(\lambda_i^L,\lambda_i^R\). As before ordinary D-components are \(e_L+\tau\lambda_i^L e_R\) and \(e_R+\tau\lambda_i^R e_L\); stars are stationary on D. All are points of the actual Segre. This affine parameter space is irreducible. Restrict to the open where ordinary slopes in each half are distinct, nonzero, and \(s_i\ne t_i\) at each i, stars have distinct slopes within their halves and avoid ordinary slopes in those halves, and marks within each half are independent in W and in C. All rank conditions used below are nonvanishing of minors (rational functions with denominators nonzero on suitable opens).

This unconstrained choice is important: we may use different clusters and different proportional-slope specializations to witness nonempty rank-opens for the two halves separately. No demand is made that the two one-half explicit constructions have identical marks or clustering patterns.

## A general one-side lemma

Let the receiver half contain x stars, source half y stars, x≤y+1, with H as above. (For the reverse half exchange x,y; both inequalities needed here hold for balanced x,y.) Suppose a cluster assembly with group count n=y+1 can leave ≥2n regular clusters. We show that the source core derivative rows, receiver core-star W constraints, and source exterior star radial constraints are all independent on the receiver's β-space on a nonempty open of the independent parameter space.

First take receiver=left to fix signs. At the central fiber, core spans and kernel bases are precisely the ones in the bilateral even proof, with x receiver stars and y source stars. The source kernel has y(b+y) relations; the receiver core-star W imposes x(y+2) conditions since \(C/W_{\rm receiver}\) has dimension \(k-x=y+2\). Initially imposing only receiver ordinary core and receiver star C-span gives \(b(y+2)\) free components of α_i. The b ordinary source exterior columns independently reduce to \(b(y+1)\) β variables, parameterizing α_i by formula (B) of that proof, with vector in the affine H quotient
\[
 \sum_{l=1}^y d_{i,l}^R g_l^R+\bigl(c_i-\sum_{l=1}^x l d_{i,l}^L\bigr)g_* .
\]
We can choose this base/spare vector at every i freely (choose d_i^L=0 in the rank witness, then c_i freely). The receiver-star W conditions (L) have x(y+2) rows; source exterior star radial conditions (R) have y rows; source internal star derivatives (S) have y² rows, and ordinary source derivative rows have by rows. All come from the same actual linear algebra, including if x≠y. For general slopes use the determinants \(t_i-s_i\) and \(T_l-s_i\), and the normalization by nonzero t_i. On the proportional specialization \(s_i=\varepsilon t_i\) the formulas from the prior proof hold verbatim.

To produce a nonzero minor, use the y+1-group cluster assembly in the source slopes t_i, take s_i=εt_i at this witness, use the source ordinary base/spare data from the prior bilateral proof, and put the source v_l^R and group rates \(\lambda_G^R\) there. On each regular cluster with group values ρ_G, let receiver \(v_l^L(i)=\rho_G^{l-1}\), \(1\le l\le x\). These columns are independent since x≤y+1 and the group values are distinct; if x=y+1 they span the entire group-coordinate space. On nonregular clusters receiver v entries can be arbitrary, since independence of receiver W marks is established on the regular clusters (compare slope coefficients at ≥2 distinct t values per group), and no part of the rank separation needs the receiver v entries there. The source W marks and all C marks are likewise independent. Test the x receiver star slopes at zero and the y source star slopes pairwise distinct and nonzero as in the even proof. Source kernel basis formulas are valid there, and receiver q independence and core condition formulas remain valid even if its star slopes coincide (the eventual open will avoid this coincidence).

After ordinary derivative row rescaling by the cluster parameter, use the same \(U_{i,l}=\beta_i(g_l^R)+A_l(z)\xi_i\) coordinates in each regular cluster. All by ordinary source derivative rows are independent in their disjoint cluster supports (regular cluster y-base, special clusters previous proofs), and have zero component on the regular ξ. On those untouched ξ coordinates, denote the independent group-column spaces by \(V_{\rm rec}=\langle v_l^L\rangle\) of dimension x, and \(V_{\rm src}=\langle v_l^R\rangle\) of dimension y. Choose distinct nonzero source star slopes T_h and choose
\[
 G_h(z)=z^{2h-1},\quad A_h(z)=h-(z-T_h)G_h(z),\quad A_0(z)=z^{2y+1}.
\]
Then \(F_A=\langle1,A_0,A_1,\ldots,A_y\rangle,\ F_C=\langle G_1,\ldots,G_y\rangle\) have dimensions y+2 and y and are disjoint on the ≥2y+2 centers by the same degree-triangular polynomial basis. The receiver star slopes zero make all (L) rows form \(V_{\rm rec}\otimes F_A\). The source star derivative (S) rows form \(\lambda V_{\rm src}\otimes F_C\), with \(\lambda=\mathrm{diag}(\lambda_G^R)\). These tensor spaces are disjoint irrespective of intersection of their group-column spaces.

The y (R) rows are \(v_l^R\otimes B_l\), with \(B_l=(T_l/z-\varepsilon)(z-T_l)G_l(z)\). Their projections modulo the temporal F_A are triangular independent representatives of F_C, with nonzero diagonal \(T_l\). Choose group rates so each source v_l^R has nonzero image modulo \(\lambda V_{\rm src}\), possible by the same nonzero rational functions of independent λ_G (V_src is a Vandermonde hyperplane with every normal coordinate nonzero). In a putative dependence among (L),(R),(S), quotient **first by the whole temporal F_A** and then by the group hyperplane \(\lambda V_{\rm src}\) in the F_C part. This kills (L) and (S) and gives independence of the remaining y source radial rows because K^{y+1}/λV_src has dimension one and the temporal representatives are triangular independent. Thus their coefficients vanish. The remaining (L),(S) rows are independent by the disjoint temporal spaces even though V_rec may equal the full group space. This proves augmented row independence.

At the finite coefficient limit the ordinary and all remaining rows are jointly independent (the ordinary rows vanish in regular ξ). The minor survives actual nonzero cluster parameter δ and a small generic perturbation of the zero receiver star slopes making them distinct. Hence this is a nonempty open in the actual, unconstrained parameters. The proof does not impose its cluster structure as a condition on the eventual open: it is just one specialization witnessing a minor.

If receiver=right, source=left, exchange x,y and use independently the source slope s_i clusters, receiver slopes t_i=ε s_i, and free quotient components \(d_i^L, c_i-\sum_l l d_{i,l}^R\) by choosing \(d_i^R=0\) in the witness. The right central C base is \(f'_i=f_i+h_i\); the source ordinary exterior has \(f_i=f'_i-h_i\). Thus its C quotient projects to the NEGATIVE of the corresponding affine vector, which gives the same zero condition (B). Its ordinary derivative pairings for source left are the negative of the corresponding formulas on differences of those vectors; this nonzero common sign does not change row independence (the star C marks remain as written, hence their formulas are unchanged). The receiver star C-span is H_R and its quotient basis is \(g_0,g_l^L,g_*\). All the one-side arguments now apply with star counts and labels exchanged. This gives the second nonempty open in the same actual independent parameter space; it need not and generally does not share cluster partition with the first witness.

## Intersect actual opens and lift

The two one-side nonempty opens in this irreducible affine parameter space meet, including the required slope coincidences avoided and the W/C-mark independence. For a common tuple, in each receiving block, independence of receiver star W constraints and source star radial constraints after the ordinary source exterior conditions shows (as in the even proof) that all b+source-star exterior columns are independent relative to the central receiver core. Consequently there are no central mixed kernel relations: precisely the x(b+x) left-core and y(b+y) right-core internal relations remain. The independent augmented rows show that every source-core kernel map into the opposite conormal's dual is injective modulo the exact core/star radial equations. The left and right derivative images are in opposite D blocks, so their direct sum is injective. The first-order minor-lifting lemma gives full column rank \(r_-S\) at generic τ. This establishes the theorem.

This proof explicitly allows different specializing data to establish each open, then genericity to choose common actual marks. The cluster constructions are used only to show the appropriate nonzero minors; they do not assert that two differing block partitions coexist literally at the eventual common tuple. The result does not cover \(k^2-1\ge S\) and does not claim Lean formalization or general AOP completion.
