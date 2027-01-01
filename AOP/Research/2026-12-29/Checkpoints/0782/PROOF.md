# True shifted upper critical ranks for growing arbitrary shift; all ranks on a matching subfamily

Mathematical proof, no Lean or priority claim. Uses the independently audited bilateral independent-point/open-set argument, its multiple shared-spare lower theorem, and the local cluster/Fourier lemmas. The new step is an even/odd temporal Fourier construction for UPPER rank with an arbitrary number of shared spare coordinates.

## The family and precise rank arithmetic

For integers q≥1, h≥max(1,ceil((q−1)/2)), set
\[
 y=qh,\quad k=2y+q+1,\quad b=2h(y+1),\quad c=b+k,\quad N=4bc,\quad S=2b+k+1.
\]
Then the r-th secant of format (2,2,b,c) fills the ambient space at the TRUE upper critical rank \(r_+=2b+2y\). Indeed \(D=k^2-1\) satisfies the exact identities
\[
 D-qS=2q^2h>0,\quad
 D-(q+1)S=2qh(q-2h-1)-4h-q-2<0.
\]
Hence floor(D/S)=q and D/S is nonintegral. Since \(N/S=2b+k-1-D/S\), its ceiling is exactly \(2b+k-1-q=2b+2y\), and its floor is one less. The earlier upper bound \(2b+k-1\) is q larger and cannot substitute for this proof.

Moreover, for every q≥1 and h≥2(q+1), this family has expected secant dimensions at **all ranks**: the genuine lower r_+-1 is proved by the earlier q+1-spare lower theorem and the proper-divisor Fourier residual lemma in Section 5. In these families q may itself grow on the order of sqrt(k) and both widths grow simultaneously. No universal claim outside the displayed families.

## 1. Bilateral source operations in a one-side parameter witness

Use two halves with y stars EACH and Q of dimension q shared spare coordinates, so \(k=2y+q+1\). The independent physical point parameter space is the same as in the shifted-floor theorem, with H decomposed as \(\langle g_0\rangle\oplus H_L\oplus H_R\oplus Q\), H_L and H_R each dimension y. Stars C vectors \(g_l^X+\rho_l^X\) (fixed Q components), ordinary left C marks f_i and right f_i+h_i with raw H-components independent; independent t_i,s_i etc. We must show each receiving block has conormal zero after imposing the actual opposite core derivative images, and then take the intersection of the two nonempty opens. Exterior-column independence is NOT required to prove fullness via surjective first derivative maps.

Consider the left receiving block with right source. For its explicit rank witness, choose 2h regular clusters, each one point per group G=1,…,y+1. Give the clusters centers z running over all 2h distinct 2h-th roots of unity, and write \(t_i=z+\delta a_i,\ s_i=\varepsilon t_i\) with local a_i distinct and ε≠0,1. This is a legal algebraic specialization in characteristic zero; the actual common parameter tuple can be chosen generically over the rational numbers afterward. All actual (nonzero δ) slopes must be distinct in each half and avoid the corresponding star slopes. Choose y source group-column vectors \(v_l^{\rm src}(G)=\rho_G^{l-1}\) for distinct group nodes ρ_G; their span \(V_{\rm src}\subset K^{y+1}\) is a Vandermonde hyperplane. Choose distinct nonzero source rates λ_G. Choose receiver v_l^{rec} as a generic independent basis of a hyperplane \(V_{\rm rec}\subset K^{y+1}\). The group choices below ensure:
* each source basis v_l^{src} has nonzero image modulo V_rec;
* each receiver basis v_l^{rec} has nonzero image modulo \(W=\lambda V_{\rm src}\), where λ is the diagonal group-rate matrix.
Both conditions are simultaneous nonempty opens: choose a hyperplane distinct from W and avoiding finitely many nonzero source vectors, then an independent basis in it avoiding W. The ordinary/star W mark independence in each half follows comparing slope coefficients at each group in two distinct clusters and using independence of the chosen columns (2h≥2). C marks independent from f_i projections and star spans, as before.

After receiver core ordinary and star-C conditions, impose the ordinary exterior source radials to parametrize the receiver conormal by the \(b(y+q)\) β variables of the previous theorem. Give the source ordinary projected spare component in cluster z the vector \(A_0(z)+A_G(z)\) where \(A_{y+1}=0\); the base component is \(g_G^R\) for G≤y, zero for G=y+1. This can be prescribed arbitrarily in the receiver quotient from the independent raw H components. Choose \(A_0(z)=0\) here. Changing to \(U_{i,l}=\beta_i(g_l^R)+\beta_i(A_l(z))\), and rescaling the ordinary source kernel derivative rows by the cluster parameter exactly as in the lower theorem, their coefficient limits decouple by clusters. They span every U-coordinate direction since each cluster has one point per group, the source deleted-group Vandermonde minors are invertible, and the group base vectors form an affine basis. Their components on the shared Q-coordinate directions ξ vanish at that finite coefficient limit.

In those remaining regular ξ coordinates the source star radial and derivative rows and receiver core-star W equations are precisely the inherited vector-valued temporal formulas
\[
 \begin{split}
 (L):&\quad v_l^{rec}(G)(S_l/z-\varepsilon) f(z),\quad
 f\in\mathrm{span}\{e_1^*,\ldots,e_q^*,A_1,\ldots,A_y,A_0\},\\
 (S):&\quad \lambda_G v_j^{src}(G)G_l(z),\quad G_l=(\rho_l^R-A_l)/(z-T_l),\\
 (R):&\quad v_l^{src}(G)B_l(z),\quad B_l=(T_l/z-\varepsilon)(z-T_l)G_l(z).
 \end{split}
\]
Here e_a^* denote the spare vectors themselves as constant Q-valued functions, \(S_l\) are receiver-star A-slopes, \(T_l\) are source-star A-slopes, and \(\rho_l^R\) are their fixed Q vectors. The star derivatives (S) come from the actual source internal kernel relations at distinct T_l, and (L),(R) are the exact star conditions defining the receiver central conormal. Showing these row families span full \(K^{y+1}\otimes Q^{2h}\) suffices.

## 2. Even/odd temporal construction in every spare channel

Distribute the y=qh labels into q channels with h labels each. For channel a, write its source label index locally j=1,…,h. Set
\[
 G_j(z)=e_a^*z^{2j-1},\qquad A_j(z)=\rho_j^R-(z-T_j)G_j(z).
\]
Let \(E\) denote the full Q-valued function space on the 2h roots of unity. Its direct decomposition \(E=P\oplus C\) is into the even and odd Fourier monomials channelwise; both have dimension qh=y, and monomial exponents are reduced modulo 2h. Write, in one channel, \(e_j=z^{2j}\) for j considered modulo h (so e_h=e_0=1), \(o_j=z^{2j-1}\) for j=1,…,h. Constant spare vectors absorb the \(\rho_j^R\) terms. The (L) temporal function space is channelwise
\[
 A=\langle 1,(z-T_1)o_1,\ldots,(z-T_h)o_h\rangle;
\]
in this formula 1 denotes the constant in that channel. The (S) rows span exactly \(W\otimes C\). The lth receiver-star (L) rows use temporal image \(A(S_l)=(S_l/z-\varepsilon)A\) simultaneously in all channels.

**Even projection of receiver rows.** In each channel the image of 1 is \(S o_h-\varepsilon e_0\). The image of \( (z-T_j)o_j\) is
\[
 -\varepsilon e_j-S T_j e_{j-1}+(S+\varepsilon T_j)o_j .
\]
Therefore projection of \(A(S)\) onto the even P-space is surjective: constant supplies e_0 (nonzero ε), and j=1,…,h−1 give successive e_j by the even triangular relations. This holds for any S with avoiding the actual slope exclusions (and in the rank witness S also chosen outside finitely many algebraic roots).

**Odd intersection of receiver rows varies with S.** To generate a pure odd vector, take coefficient c_h=1 on the j=h image, then choose recursively
\[
 c_j=-(S/\varepsilon)T_{j+1}c_{j+1}\ (j=h-1,\dots,1),\qquad
 c_0=-1-(S/\varepsilon)T_1 c_1
\]
on the other images and constant. The even coefficients cancel exactly (including the cyclic \(e_h=e_0\)). The odd vector is
\[
 \sum_{j=1}^{h-1}(S+\varepsilon T_j)c_j o_j+
       (\varepsilon T_h-(S^2/\varepsilon)T_1 c_1)o_h .
\]
As polynomials in S the h coefficient functions are independent: for j<h the smallest nonzero degree is h−j, since all T_j and ε are nonzero; the last coefficient has nonzero constant \(\varepsilon T_h\). These lowest degrees are distinct. The h=1 expression has nonzero constant and is also valid. Hence the odd vectors obtained from \(A(S)\cap C\) span the entire odd space of this channel as S varies. For generic distinct y receiver slopes S_l, their intersections jointly span C on ALL q channels: on each channel some determinant involving h of these slopes is a nonzero polynomial by the independent coefficient functions, and the finite product of the conditions remains nonzero. Each channel intersection vector can be chosen independently within \(A(S_l)\) by using the constant/base functions supported only on that channel. Avoid any S that would make the evaluations degenerate; these are additional finite nonvanishing conditions.

**Even projection of source radial rows.** In channel a the jth radial \(B_j=(T_j/z-\varepsilon)(z-T_j)o_j\) has even part \(-\varepsilon e_j-T_j^2e_{j-1}\). Choose all T_j distinct nonzero avoiding the centers and so that these h even vectors per channel are independent (at T_j=0 they give the cyclic even basis times −ε, so the determinant polynomial is nonzero; a generic distinct nonzero perturbation works in all channels). Thus the y radial even vectors across all channels form a basis of P. The previous odd-intersection argument applies to any such nonzero choices of T_j.

## 3. Group quotient argument for surjectivity

The (S) rows furnish \(W\otimes C\) with W=λ V_src. The (L) rows, for receiver basis v_l^{rec}, include \(v_l^{rec}\otimes(A(S_l)\cap C)\). Projecting their group vectors modulo W gives all of \((K^{y+1}/W)\otimes C\): that group quotient has dimension one, each receiver basis image is nonzero by choice, and the union of the temporal odd intersections spans C per Section 2. Together with the (S) rows, this gives the entire \(K^{y+1}\otimes C\) in the augmented row span.

Now quotient by this full odd space. The even projection of (L) supplies \(V_{\rm rec}\otimes P\), since every A(S_l) projects surjectively onto P. The even projections of the source radial (R) rows are \(v_l^{src}\otimes B_l^{even}\) where the temporal vectors form a basis of P. Projecting group coordinates further modulo V_rec, each source group image is nonzero. These rows give all \((K^{y+1}/V_{\rm rec})\otimes P\). Thus the entire \(K^{y+1}\otimes E\) is spanned by (L),(S),(R) jointly. Together with the ordinary derivative rows on U, all β coordinates are spanned at the finite coefficient limit.

This gives a nonzero full-column-rank minor of the augmented conormal-plus-derivative rows after rescaling. It persists for actual nonzero δ; the actual parameters lie in a nonempty rank-open of the independent bilateral point parameter space. In particular no nonzero receiver conormal annihilates all source internal kernel derivative images. For the reverse receiving block use an independent one-side witness with exchanged half roles; as in the prior bilateral proof its exterior ordinary C vectors project with the harmless opposite sign. The two rank conditions are nonempty opens in the same irreducible parameter space, so choose a common actual tuple. In each D-block the derivative images of actual source kernel relations span its central cokernel. Since these images land in opposite blocks, the whole first derivative map from the central kernel to its cokernel is surjective (at least the displayed bona fide internal relation vectors suffice). The elementary pivot-minor lifting lemma proves full ambient tangent rank at \(r_+=2b+2y\). This is the actual shifted upper critical rank by Section 1.

## 4. Why there is no hidden root-of-unity rationality assumption

The above uses distinct algebraic centers z, which exist in any algebraically closed field of characteristic zero. All temporal arguments are identities in the quotient by \(z^{2h}-1\), whose roots are distinct. They are not claims about roots of unity in a finite field or about real ordering. The nonzero minor of the original tangent matrix is a polynomial with rational coefficients in the unrestricted point parameters. Since it is nonzero at some algebraic/generic specialization, it is not the zero polynomial and has a nonzero rational specialization. The first-order limit is taken only after legal row rescalings, and within-cluster collisions at δ=0 are never asserted to be valid original tangent points.

## 5. Lower true rank and full classification for h≥2(q+1)

The shifted-floor theorem with shared spare count q' = q+1, x'=y−1,y'=y gives rank \(2b+k-q'-1=r_+-1\). It needs regular centers in both group counts n=y+1 and n=y. For n=y+1, b=2h n so there is no residue and the number 2h of regular clusters satisfies \(T(y,q+1)\le2h\) if h≥2(q+1). For n=y=qh:
* If q=1, then b=2h(h+1) divisible by y=h, leaving \(2(h+1)\) regular clusters, more than the required \(T(y-1,2)\).
* If q=2, b=2h(2h+1) divisible by y=2h, leaving 2h+1 regular clusters, more than \(T(y-1,3)\).
* If q≥3, b=2h y+2h. Use two positive-residue special Fourier clusters of size \(y+h\), leaving precisely \(2h-2\) regular clusters of size y. These special clusters have independent ordinary derivative rows by the following elementary proper-divisor extension of the Fourier proof: for any proper divisor u of a group count n, take a special cluster of size n+u, shift exponent p=u and exponents I along each of the u cycles (length n/u+1) with exactly one omitted index per cycle, then omit one additional index overall. This leaves n−1 exponents with maximum run length n/u, and the missing h-indices of the Fourier recurrence form an interval of length u. Any block of n/u+1 consecutive p-shift h-indices has at most one in that interval: differences between distinct positions are a u, \(1\le a\le n/u\), with circular distance at least u in a cycle of total modulus n+u. The same graph of boundary-zero and internal-equality conditions from the Fourier proof forces every F-entry to be zero, proving full ordinary row-rank in that cluster. Apply with n=y and u=h (proper since q≥3). No new star constraints are introduced. The q+1-spare shifted-floor proof permits any such fully independent nonregular clusters, with their spare data embedded in its first shared coordinate.

In the last case \(T(y-1,q+1)\le2h-2\) since \((y-1)/(q+1)=h-(h+1)/(q+1)<h-2\) under h≥2(q+1). Thus both group assemblies leave enough regular clusters. All the lower proof's arithmetic and rank hypotheses hold. It proves independence at \(r_+-1\), the actual lower critical rank because D/S is strictly between q and q+1. Fullness of r_+ was proved above; the adjacent ranks give every secant dimension.

The unresolved general shifted-ceiling problem therefore survives outside this family and earlier families; this is not a proof of all AOP formats or of arbitrary minimum factors. 
