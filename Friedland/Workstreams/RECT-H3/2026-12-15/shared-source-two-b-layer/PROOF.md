# Exact full layer \(E=2b\) by normalized shared whole-source derivatives

**M.** In strict rectangular H3 let \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\), \(r=\lceil abc/(L+c)\rceil\), \(E=ab-r\). Then the actual \(r\)-point tangent sum is onto, with original integer-grid witness, in either of the following cases:
\[
 E=2b,\qquad\text{or}\qquad E=2b-1,\ 2c\le(a-2)L+1 .
\]
There is no additional width, aspect, or parity gate. In the second case the displayed critical constraints force \(c=((a-2)L+1)/2\) and \((a-2)L\) odd. The first case is the strict previously unaddressed offset \(\eta=a-3\) in the \(k=1\) notation \(d=b-1-\eta\), and has \(t_{\rm can}=1,\ E>L\) whenever it is admissible. This assertion does not claim priority over every archived construction.

## Actual shared-factor quotient and simultaneous first jet

Use generic affine factors \(x_i\in A,\ z_i\in C\) for all \(r\) labels (dimensions \(a,c\)); the products \(R_i=x_i\otimes z_i\) are independent because \(r<ac\). Put \(W=(A\otimes C)/\langle R_i\rangle\). Write \(U_i\subset W\) for the projection of \(A\otimes z_i+x_i\otimes C\). The middle-factor arms already fill \(B\otimes\langle R_i\rangle\) for **every** choice of middle factors. Thus the rank question is exactly surjectivity of
\[
 M(y):\bigoplus_i U_i\longrightarrow B\otimes W,\qquad (u_i)_i\longmapsto \sum_i y_i\otimes u_i .
\]
Every vector in this fixed domain comes from real tangent directions in the two other arms, because \(U_i\) is their projected image; neither the quotient nor these spaces depend on \(y\). These starting definitions are those of Friedland/Research/2026-12-09/row-collision-transport/PROOF.md, §1, at main f96d030f108cd0b7af29f4328f4be52afa4f2b0a. The full simultaneous true-kernel use below replaces its selected pairwise crosses.

Let \(J_0,\ldots,J_{b-1}\) be the groups of labels assigned to the \(b\) middle coordinates. Initially \(y_i=e_g\) for \(i\in J_g\). Put \(U_{J_g}=\sum_{i\in J_g}U_i\). The kernel of \(M_0=M(y)\) at this specialization is the direct sum of all \(\ker(\bigoplus_{i\in J_g}U_i\to W)\); its cokernel is the direct sum of \(W/U_{J_g}\). For each directed edge \(g\to k\), choose a distinct pivot label \(i\in J_g\) and set \(y_i=e_g+\epsilon e_k\); unused owners remain at \(e_g\). Choices for all groups take effect at the **same** \(\epsilon\). Let \(F_k\in U_{J_k}^\perp\) be a putative cokernel annihilator of the projected first derivative on the entire \(\ker M_0\). For each source \(J_g\) there exists a **single** \(G_g\in W^*\) such that
\[
 \left.G_g\right|_{U_i}=
 \begin{cases}
   \left.F_k\right|_{U_i},&\text{if pivot \(i\in J_g\) was routed to \(k\)},\\
   0,&\text{if \(i\) was stationary}.
 \end{cases}
 \tag{1}
\]
Indeed the first derivative pairing on this source's local summation domain is precisely the tuple of these restrictions. Its vanishing on the local kernel is equivalent to factoring through summation, which is equivalent to restriction of a functional on \(W\). Conversely (1) is sufficient, and the local sources together account for the whole kernel. This is ordinary differentiation of the actual tangent map, not a presumption that different images of one shared source are independent.

## Vanishing along a whole sending group

View \(F_k,G_g\) as bilinear forms, equivalently maps \(C\to A^*\), vanishing radially at all pairs by membership in \(W^*\). Assume each receiver group has size \(n=a-2\), and each source has at least one stationary label. Then \(F_k\) is supported on the 2-plane \(P_k=\langle x_i:i\in J_k\rangle^\perp\), and \(G_g\) is supported on the hyperplane \(H_\ell=x_\ell^\perp\) of any stationary label \(\ell\in J_g\). If \(i\) sends to \(k\ne g\), (1) says
\[
                 F_k z_i=G_g z_i,\qquad x_i^tF_k=x_i^tG_g .
\]
Generically \(P_k\cap H_\ell\) is a line, and \(x_i\) evaluates nontrivially on it: \(x_\ell,x_i\) come from distinct labels outside \(J_k\), so their restrictions to \(P_k\) are arbitrary independent covectors generically. The radial equation at \(i\) thus forces \(F_k z_i=G_g z_i=0\). This holds at **every** pivot of \(J_g\), while at stationary labels \(G_gz_\ell=0\) directly by (1). Hence \(G_g\) vanishes on the span \(Z_{J_g}\) of all the source's third factors.

For the chosen edge \(g\to k\), and any \(l\in J_g\setminus\{i\}\), we now have
\[
    x_i^tF_k(z_l)=x_i^tG_g(z_l)=0,\qquad x_l^tF_k(z_l)=0 .
\]
The two evaluations on \(P_k\) are independent generically (two distinct labels outside \(J_k\)). Thus \(F_kz_l=0\), and in combination with the pivot step \(F_k\) vanishes on **all** \(Z_{J_g}\). These rank-open conditions are simultaneous for the finitely many labels and edges, as each is a nonempty open in the same irreducible generic factor space. They do not depend on the actual choices of the cokernel conormals.

## Cyclic allocation and residual radial rank

Set \(n=a-2\). If \(E=2b\), then \(r=nb\), and use all groups \(J_k\) of size \(n\). Send the \(n-1\) pivots of each group to the next \(n-1\) groups cyclically (one per group), leaving one stationary owner. All targets thus receive \(n-1\) distinct source groups. If \(E=2b-1\), take \(J_0\) of size \(n+1\) and all others of size \(n\). Use the same cyclic arrows but omit every arrow into \(J_0\). There is no cokernel at \(J_0\): its bilinear support after killing own first and third factors has first dimension 1, third dimension \(c-n-1\), and the other \(r-n-1\) radials span because \(r\ge c\). The last inequality holds throughout strict H3, since \(ab>L+c\) and thus \(r\ge c+1\). Every other group remains a recipient with \(n-1\) distinct sending groups of size at least \(n\). No group sends from more than \(n-1\) pivots, so each has a stationary owner in both cases.

Every recipient \(F_k\) consequently kills its own \(n\) third factors and the third factors of all \(n-1\) groups sending to it, at least \(n^2\) actual labels. Fix any \(n^2\) of these, including the owner list. If \(c\le n^2\), that annihilator is already zero. Otherwise, quotient the first factor by its \(n\) own first marks and the third by these \(n^2\) third marks. The remaining \(r-n^2\) radial products of generic pairs project to generic products in dimensions \(2,c-n^2\): after fixing the owner first factors and the \(n^2\) third factors, all other label pairs project freely. Maximal rank up to the dimension follows by choosing coordinate products. The earlier generic rank conditions coexist on the intersection of finitely many nonempty opens of the original factor space. Thus \(F_k=0\) provided
\[
                 r-n^2\ge2(c-n^2),\qquad\text{equivalently }2c\le r+n^2 .
\]
For \(E=2b\), the critical inequality \(cE\le rL\) gives exactly \(2c\le nL=nb+n^2=r+n^2\). For \(E=2b-1\), this is the stated gate. In that neighboring case the strict lower endpoint \((r-1)L/(E+1)<c\) equals \(nL/2<c\), so the gate is precisely the single rounded width claimed.

Every \(F_k\) therefore vanishes. The projected derivative maps \(\ker M_0\) onto \(\operatorname{coker}M_0\). To finish the actual rank argument, choose domain columns whose images give an initial basis of the image, and domain columns in the original kernel whose derivatives project to a basis of the cokernel. Their determinant in the full target has nonzero coefficient at \(\epsilon^d\), \(d=\dim\operatorname{coker}M_0\), since each kernel column is divisible by \(\epsilon\) and the leading matrix is block triangular with both diagonal blocks invertible. Thus \(M(y(\epsilon))\) is onto at a finite complex \(\epsilon\), and the actual three-arm tangent matrix is onto by the fixed middle-arm quotient. A nonzero full minor of that actual matrix has total degree at most \(2abc\), so interpolation in each coordinate gives a witness on \(\{0,\ldots,2abc\}\). This is a mathematical proof of the two stated layers, not finite-width extrapolation, and does not settle arbitrary \(E\).

The layer is unbounded in both first axes: for every integer 4≤a≤b, take c=floor((a−2)(a+b−2)/2). It is strictly between b and (a−1)(b−1): the lower bound uses a−2≥2, and twice the difference between the latter endpoint and the unfloored value is a(b−a)+2a−2>0. For E=2b, the interval between the lower and upper critical endpoints has length aL/[2(2b+1)]>1 since a≥4, L≥b+2. Thus the chosen floor lies in the critical interval.
