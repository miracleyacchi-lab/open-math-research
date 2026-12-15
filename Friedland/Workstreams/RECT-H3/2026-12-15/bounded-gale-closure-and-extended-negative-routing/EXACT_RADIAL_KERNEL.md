# Exact radial kernel and the small-contact exclusion

**Consequence.** All the conclusions on the *excluded* region of ADJUSTABLE_ASPECT.md extend to its entire hypothesis (C), **without** the residual restriction (7). In particular the original tangent sum and the integer-grid consequence hold for every strict rectangular H3 format such that, for some integer \(z\ge10\),
\[
 X=b/a,\qquad a\ge100z X^{(z+1)/(z-2)},\qquad
 c\ge\max\{100,6(z+1)\}X^2a.
\]
This remains a sufficient high-third-axis theorem, not unrestricted H3.

We give a new obstruction valid independently of the numerical regime above. Use the conventions and pinned sources in CONTACT_PLANES.md, specifically the fixed-\(T\) contact geometry, the exact movement identity of uniform-high-rank-contact/PROOF.md, the upper span bound of all-equality-and-negative-transfer/CONTACT_SHADOW.md, and the auxiliary submersion in non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md.

## Exact radial kernel

Assume a hypothetical generic defect, with \(p<c\). Put \(P_i=P\cap K_i\), of dimension \(s\), and \(S=\sum J_i=P^\perp\subset W^*\), of dimension \(H=E-p\). Let \(\mathcal R=\langle R_1,\ldots,R_r\rangle\subset A\otimes B\) be the independent marked radials. Let \(\mathcal M\subset P\otimes P^\perp_{\rm amb}\) be the span of \(G\otimes R\) from small connected neighborhoods in the smooth fixed-\(T\) fiber, as in CONTACT_SHADOW.md. Here \(P^\perp_{\rm amb}\) is before quotienting by \(\mathcal R\). We claim the **exact** identity
\[
            \mathcal M\cap(P\otimes\mathcal R)
                      =\bigoplus_{i=1}^r P_i\otimes R_i.           \tag{8}
\]
Indeed the right side lies in \(\mathcal M\): at each fixed pair, varying the third label realizes an open subset of \(P_i\). Given any \(\eta_i\in J_i\), the fixed-\(T\) projection theorem realizes this pair velocity by a smooth local curve in the fiber. Every \(G_i\in P_i\) extends along that curve as \(G_i(\tau)\in P_i(\tau)\), since the intersections have constant dimension. The resulting tensors remain in \(\mathcal M\) by the same fixed-pair vertical span argument at nearby points. Hence
\[
       G_i\otimes dR_i(\eta_i)+\dot G_i\otimes R_i\ \in\ \mathcal M.
\]
After the radial quotient these derivatives span \(\sum_i P_i\otimes J_i\). By exact movement that sum equals \(\sum_i F_i\otimes J_i\), of dimension \(pH-\dim\mathcal U_J\), where \(\dim\mathcal U_J=\nu+rw-cp+rj\). The contact shadow upper bound is precisely
\[
 \dim\mathcal M\le p(N-p+c)-\nu-r(2w+j)
                =rs+pH-\dim\mathcal U_J.
\]
Thus the kernel already exhibited and the projected lower bound attain this dimension. This proves (8). In particular, if \(\sum_{i\in I}G_i\otimes\beta_i=0\) in \(P\otimes S\), with \(G_i\in P_i,\ \beta_i\in J_i\), expand
\[
       \sum_{i\in I} G_i\otimes X_i=\sum_{j=1}^r G'_j\otimes R_j,  \tag{9}
\]
where \(X_i\) are the ambient pair tangent lifts of \(\beta_i\). The displayed derivative and (8) imply \(G'_j\in P_j\) for every \(j\notin I\). Derivative corrections and choices of radial lifts affect only the selected coefficients.

## Compression to a small old support

Put \(u=H-m\ge0\). Let \(t<a\) be positive, \(R_0=r-t\ge t\), and assume
\[
 K=\min\{1\le k'\le a:k'(a+b-k')>R_0\},\qquad
 2K(R_0-t+1)>tN+(t-1)R_0.                                       \tag{10}
\]
Then a necessary condition is
\[
                         t s\le (u+1)p.                           \tag{11}
\]
Choose one generic \((u+1)\)-plane \(V\subset S\). Since \(m\ge1\), it intersects each \(J_i\) in precisely a line generically, simultaneously for all labels. Let \(\beta_i\) represent that line. The family is permutation-equivariant **before** selecting any labels, by the irreducible Grassmann bundle construction. Thus at any \(t<a\) selected labels their lifts \(X_i\) are independent modulo the selected radials, by the selected-line argument of DUAL_SUBMERSION.md. Explicitly, a nonzero projective first velocity cannot lie in the span of the selected first factors modulo its own line: by symmetry fixing its label it would then lie in every such span, whose intersection is its own line. The analogous assertion holds for second velocities. Projecting a relation modulo the selected first factors kills the coefficients with nonzero first velocities, using independence of the selected second factors; reverse the roles for the rest.

If (11) fails, the map \(\bigoplus_{i=1}^t P_i\to P\otimes V\) given by \((G_i)\mapsto\sum G_i\otimes\beta_i\) has a nonzero kernel. Take a general nonzero element on the constant-rank open. This is again an irreducible family, symmetric in the old labels \(j>t\). In (9) at least one old \(G'_j\) is nonzero by the selected-lift independence (apply scalar functionals on \(P\)). The old coefficients belong to the span of the selected \(G_i\) by radial independence, so their span has dimension \(1\le e\le t\). Write \(G'_j=F(v_j)\) in a basis of that span, with \(F:\mathbb C^e\hookrightarrow W\). Every \(e\) old coefficient columns \(v_j\) are independent by old-label permutation symmetry: some subset is independent, and the statement is invariant under all basis and lift choices. Choosing generic kernel elements above did not change the original dominance over the old pairs.

Now \(F\) is a nonzero annihilator of the auxiliary differential of \(\sum_{j>t}v_j\otimes R_j\). Indeed its image lies in \(W\), and every \(F(v_j)=G'_j\) is separately singular at mark \(j\) by (8)–(9). This contradicts the uniform auxiliary submersion, whose condition (3) holds at \(e\le t\) by (10). This proves (11). No assumption of independent random \(P_i\) or \(J_i\) is used.

## Closing (7)

If (C) held with a defect, the residual theorem gives \(d\ge1,\ E<2L,\ p<c,\ j=0,\ m<.0271a,\ a\ge1000\) and \(r>.979N\). Thus \(s=d-u\). If \(u=0\), then \(s=d\) and the common tangent theorem applies as in CONTACT_PLANES.md. Suppose \(u\ge1\). By \(hE=rd+\sigma,\ \sigma<2r,\ E<2L,\ L/r<2/(.979a)\), we have \(h/r<(d+2)/E\) and
\[
         (c-w)/r\ge 1-h/r-L/r > (L-2)/E-L/r > .49 .
\]
The movement inequality for \(p<c\) gives
\[
 u<\frac{hm}{c-w}<\frac{(d+2)m}{.49E}\le6.13\,md/E<.084d,
\]
using \(E\ge1.998a\). Hence \(s>.916d\). Take \(t=\lfloor(u+1)p/s\rfloor+1\), which violates (11). We have
\[
             t<\frac{2(6.13)}{.916}m+1<13.4m+1<.365a .
\]
Condition (10) holds by the uniform submersion estimates of CONTACT_PLANES.md for \(t\le a,\ e\le.75a\); these use only \(a\ge1000,\ N\ge a^2,\ r>.979N\). This contradiction removes (7), as claimed. Interpolation of a nonzero full tangent minor gives the original integer grid by CONTACT_PLANES.md.
