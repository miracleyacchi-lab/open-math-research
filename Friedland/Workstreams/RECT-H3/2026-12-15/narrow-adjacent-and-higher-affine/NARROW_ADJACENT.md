# Generic tall diagonal slopes and narrower adjacent layers

## Results and dependencies

Work in strict rectangular H3 with \(E=2b-1\), \(n=a-2\), \(N=b-1\), and \(\mu=2c-r-n^2\), where \(r=n(N+1)+1\). The true middle-axis derivative, private broadcast, multiple broadcast, and mixed \(t\)-cell proofs are in shared-source-two-b-layer/PROOF.md at 2ec6d5e2a581df811abdd78549645d220c55aa46 and the companion manuscripts h3-private-broadcast-two-b-minus-one, h3-multiple-broadcast-above-half, and h3-all-mixed-t-wide. Here \(t=2\mu-n\) is **not** the canonical budget parameter.

The new tall slope test proves:
1. For \(n\ge3\), \(0\le\mu\le\lfloor(n+1)/2\rfloor\), no width restriction at all.
2. For \(t\ge2,\ n\ge3t-2\), no width restriction at all.
3. In particular the complete adjacent layer for \(n\ge3,\ N\ge3n-3\), and additional narrow instances whenever \(n\ge3t-2\).

These are mathematical results conditional only on the cited actual-derivative and exterior-mixed manuscripts. Unrestricted H3 and the remaining adjacent layer \(n<3t-2\) are not consequences. This section replaces cyclic Hall, not the proof of the actual graph.

## Diagonal-slope test for the actual tall form

In any component let \(d\) be its short labels per group, \(\lambda\) its tall labels, \(s\) its short residual dimension, \(m=dN+\lambda,\ C=(m+nd+s)/2\), \(h=m-C\), \(D=C-nd\). After all other unknowns have been fixed, the difference of two tall extensions is supported on the fixed two-plane annihilating every tall first mark except the carrier \(x_p\). The difference kills every tall node except the carrier if the carrier belongs to this component. Put \(\delta=1\) in that latter case, otherwise zero. Let \(Q\) be the product of the \(\lambda-\delta\) forced tall roots, \(P=(z-z_p)^\delta\), and choose covectors \(f,g\) in the two-plane with \(f(x_p)=1,\ g(x_p)=0\). Dividing out forced factors, this homogeneous form is exactly
\[
      G=Q\big(f P u+g v\big),\quad
      \deg u<C-\lambda,\quad\deg v<C-\lambda+\delta .
\]
Its carrier projection, after division by \(P\), is \(Qu\) in the scalar ambient space of degree \(<C'=C-\delta\). At the \(dN\) short nodes the sole remaining equations read \(v(z_l)=\beta_l u(z_l)\), with \(\beta_l=-P(z_l)f(x_l)/g(x_l)\). The short first marks in this component are freely selectable with the tall first marks fixed. Thus the \(\beta_l\) range independently over a dense set (indeed every scalar is obtainable), and the nonzero denominators are an open condition. These short first marks are fixed only *after* taking the intersection with the other rank opens. Changing a slope does not change any scalar window polynomial subspace.

Suppose \(0\le \rho=dN-(C-\lambda+\delta)=h-\delta\), and \(C-\lambda\le dN\), as in the applications. Let \(H\) be a parity-check matrix of the scalar degree-\(<C-\lambda+\delta\) Reed–Solomon code on the short nodes. Every \(\rho\) columns of \(H\) are independent: this follows from deletion of \(\rho\) positions and Vandermonde interpolation, and implies the same for every set of at most \(\rho\) columns. For any fixed scalar subspace \(V\subset \mathbb C[z]_{<C'}\) depending only on nodes, the intersection with the carrier image \(B_*\) is the kernel, on \(W=(V\cap Q\mathbb C[z]) / Q\), of
\[
                         H\,\operatorname{diag}(\beta)\,\operatorname{ev}_{\rm short}.
\]
The evaluation in this formula is injective. If its rank is \(u_0=\dim W\), choose \(\min(u_0,\rho)\) independent evaluation rows, and set the corresponding \(\beta\) to one and the others to zero. The resulting map has rank \(\min(u_0,\rho)\). Hence this maximum rank holds generically, simultaneously for any finite list of fixed \(V\)'s. No randomness assumption about the plane \(B_*\) is made. Projection of \(G\) itself is injective: if \(u=0\), then the \(dN\) evaluations kill \(v\).

In particular take \(V_j\) to be the scalar window space with \(nd\) short roots, after dividing out \(P\). Its dimension is \(D-\delta\). Evaluation on the \(\lambda-\delta\) tall roots of \(Q\) has rank \(\min(D-\delta,\lambda-\delta)\) by Vandermonde, as these roots lie outside the window. Therefore
\[
                 \dim(V_j\bmod B_*)=\min(D-\delta,C'-B),
 \qquad B=nd+s-\lambda+\delta ,
\]
when \(B\ge0\); more generally replace \(B\) by \(\max(0,B)\). This works even when \(C'<2nd\). Common genericity with the full exterior span of the true varying recipient spaces follows as usual: the diagonal test uses the fixed component data and the exterior tests hold on a nonempty open of the same fixed-data space. The marks outside the component are still available independently by recipient.

## Private and single-residual components

For \(1\le\mu\le\lfloor n/2\rfloor\), use the preceding private broadcast proof verbatim through its carrier equation. All its group counts, actual rank opens, radial counts and pencil witnesses are valid for \(N\ge n+1\), automatic from \(a\le b\). The extra \(s=0\) component when \(\mu=1\) has no short form. In each \(s=1\) component, \(d\ge2,\ \lambda\ge1+2\delta\), and \(K=N-n+1\). The two inequalities
\[
 D-\delta-K=\tfrac12((d-2)(N-n)+\lambda-1-2\delta)\ge0,\qquad
 C'-B-K=\tfrac12((d-2)(N-n)+3\lambda-3-4\delta)\ge0
\]
show that each carrier window by itself has quotient rank at least the total number \(K\) of carrier lines. Hall–Rado follows immediately for every subset; no cyclic-window intersection is required. The \(\mu=0\) case is already in shared-source-two-b-layer.

For every ordinary multiple-broadcast component \(d=2,s=1,\lambda=1,\delta=0\), use \(n-1\) noncarrier slots, one per pivot, and \(K=N-n+1\) carrier lines. Here \(D=C-B=K\), and each single window again suffices by the slope test. In case \(t=1\) the remaining thin component \(d=s=1,\lambda=(n+3)/2\) has \(D=(N-n+\lambda+1)/2\). When \(N\ge3n\) the earlier proof applies. For \(N<3n\) and \(D\ge\lambda\), its old raw slot evacuation is valid, with at most \(K_1=\max(0,N-(n-1)\lambda)\) carriers; the true scalar budget gives \(C-B\ge K_1\), and \(D\ge K_1\) since \((n-1)\lambda\ge3n\) for odd \(n\ge5\) (for \(n=3,\ N\le8\), \(K_1\le2<D\)). The slope test and Hall finish. When \(D<\lambda\), use *only* the \(U=n-\lambda+1=(n-1)/2\) pivots not marked in this component, now including the old carrier. All marked \(L_l=0\), so for every used pivot the \(\lambda\) tall rows are directly its projected evaluations, and any \(D\) assigned recipient lines admit independent representatives by their full scalar spans and injective evaluation. The tested Hall bound holds since each evaluation space has dimension \(D\). Capacity \(UD\ge N\): for odd \(n\ge5\), \(UD-N\) is nondecreasing in \(N\) and at \(N=n+1\) equals \((n-5)(n+3)/8\); for \(n=3\) there is no integral \(D<\lambda\).

## Large mixed component with narrower width

Assume \(t\ge2,\ n\ge3t-2\) and write \(n=3t-2+2q\), \(q\ge0\). The large component of h3-all-mixed-t-wide has \(d=s=t,\lambda=2t+q\), \(D=(t(N-n)+\lambda+t)/2\), with one outside carrier. The other components are ordinary as above. For \(N\ge3n\) the earlier proof applies.

If \(D\ge\lambda\), every noncarrier test (including triple allocation, auxiliary roots, and the exterior lift) is unchanged: the exterior proof needs \(n\ge2t\) and \(D>t\), and the unmarked bin proof uses \(\lambda\ge2t+r_0\) because \(q\ge r_0=q\bmod t\). Neither needs \(N\ge3n\) separately. Let \(K_c\) be the number of complete carrier blocks and \(A_c\) the dimension of the possible last-block ambiguity. As in that proof, after deleting dummy columns the total \(K_ct+A_c\) is at most \(\max(0,Nt-(n-1)\lambda)\). The scalar budget bounds it by \(C-B\), and
\[
          D\ge Nt-(n-1)\lambda
\]
for \(N\le3n-1\) because \((2n-1)\lambda\ge t(N+n-1)\), using \(\lambda\ge2t\). Each single carrier-window space modulo \(B_*\) therefore has rank at least \(K_ct+A_c\). After projection out of the ambiguity image it has rank at least \(K_ct\), so Hall–Rado holds without any cyclic estimate. If the partial-last ambiguity is operative, also justify the needed full \(t\)-column injectivity of that last block modulo \(B_*\): \(D\ge\lambda\ge2t\), and \(C-B=h+\lambda\ge\lambda\ge2t\) (here \(h\ge0\)). Thus each short window modulo \(B_*\) has rank at least \(2t\) before imposing the last-block test. The exterior span gives the injectivity on a nonempty open. This supplies precisely the leading-coefficient argument of the predecessor.

If \(D<\lambda\), still \(D\ge2t\) since \(N-n\ge1\) and \(\lambda\ge2t\). Also \(t(N-n-1)<q=(n-3t+2)/2\), so \(N\le2n\). There is a simpler evacuation using at most two short recipients per moving pivot, leaving no receiver at all for the carrier. At each pivot choose \(2t\) tall rows, including its own special coordinate when it is marked. Use the full exterior-span statement for that coordinate projection: a shorter list of rows is surjective because \(2t\le D\). Place the assigned \(t\)-column blocks in disjoint coordinate \(t\)-sets of these rows, in the multilinear determinant test. Cross rows use a recipient's value at its own marked tall pivot only, a fixed multiple of the special coordinate, exactly as before. Each marked special row kills that value first, since at most one assigned block can use its coordinate; every other chosen row is now a diagonal coordinate test. Even if the row lists at different pivots differ, cross values at extra rows all vanish after this first step. Multilinearity restores the actual arbitrary planes. With all short forms zero, the genuine tall extension also vanishes: its support annihilates all \(n+1\) tall first marks and its third evaluation kills all tall labels, while its radials force zero at all short labels, spanning the third component. This removes the \(D\ge\lambda\) gate.

Lastly criticality gives \(t\le(2n^2+5n+2)/(2N+1)\), and \(t\equiv n\pmod2\). If \(N\ge3n-3\) and \(n\ge7\), this bound is strictly less than \((n+4)/3\) because \((6n-5)(n+4)-3(2n^2+5n+2)=4n-26>0\). The first same-parity violation of \(n\ge3t-2\) would have \(t\ge(n+4)/3\). For \(n=3,4,5,6\) and \(N\ge\max(n+1,3n-3)\) the critical bound and parity directly imply the same desired conclusion, with one parity check: for \(n=5,N=12,t=3\), one gets \(r=66,\mu=4,2c=95\), impossible; at \(N\ge13\) the bound is \(77/27<3\). For \(n=3,4,6\) the upper bounds on \(t\) are respectively \(35/13,54/19,104/31\). The true derivative and integer-grid bridge stay unchanged.
