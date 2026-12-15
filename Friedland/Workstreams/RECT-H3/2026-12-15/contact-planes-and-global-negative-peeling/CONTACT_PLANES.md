# Contact planes in the dual submersion: a linear-width, linear-threshold band

**Paper result.** In the strict rectangular H3 range put
\(N=ab,\ L=a+b-2,\ r=\lceil Nc/(L+c)\rceil,\ E=N-r,\ d=E-L,\ h=r-c,\ \sigma=rL-cE\).
Then the original tangent map is surjective, and hence admits an integer-grid witness, if
\[
             a\ge1000,\qquad a\le b\le 11a/10,\qquad c\ge100a.       \tag{A}
\]
There is no condition on the unknown Gale ranks or on the deficit \(d\). The estimates are not optimized. In particular the proof works when \(E\ge c\): it does **not** assume \(p<c\). This addresses a region, not unrestricted H3.

## Dependencies and conventions

Paths in this section are under Friedland/Workstreams/RECT-H3/2026-12-15 at base c703cfc34e3274b24fd9f8cbdc486789e953cd23. We use the common-contact results of uniform-high-rank-contact/{LIFTS,PROOF}.md; all-equality-and-negative-transfer/CONTACT_SHADOW.md and the vertical improvement in non-equality-routing-and-bounded-obstructions/CONTACT_REFINEMENTS.md; the auxiliary submersion of non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md, condition (3); and the vanishing theorem in diagonal-threshold-and-larger-defect-free-band/COMMON_TANGENT.md. The omitted-label inequality from the last directory's OMITTED_CONTACT.md is compatible with the proof and also forces a nonzero contact radical when there is a defect; no lower bound on the number of omitted labels is needed.

Work over the complex numbers. If \(d=0\), each \(K_i=0\) and the result is immediate. Suppose \(d\ge1\) and a generic defect exists. Write \(R_i=x_i\otimes y_i\), \(W^*=(A\otimes B)/\langle R_i\rangle\), of dimension \(E\). The projective pair tangent \(U_i=A/\langle x_i\rangle\oplus B/\langle y_i\rangle\) embeds as \(K_i^\perp\subset W^*\). Let \(T:C\to W\) be a general right annihilator, \(P=\mathrm{im}(T)\), \(p=\dim P\), \(F_i=Tz_i\) of rank \(k\). Write \(s=\dim(P\cap K_i), w=p-s\). On \(B_i=U_i\cap P^\perp\) let the restricted Hessian of \(F_i\) have rank \(j\) and radical \(J_i\) of dimension \(m=L-w-j\). We use
\[
 S=\sum_i J_i\subseteq P^\perp,\quad H=\dim S,\quad
 \Delta=(a-1-k)(b-1-k),\quad
 \delta=m-L+2k+\lambda\ge0,
\]
where \(\lambda\) is the rank of evaluation against \(P\) on the full Hessian kernel in \(U_i\). Here \(H\) is a dimension, not a Hessian. Since the true left relations of dimension \(\nu+\sigma>0\) have their projected pair velocities in the \(J_i\), and radial lifts are unique, \(m\ge1\). All genericity statements below refer to the irreducible incidence bundle over the open set of configurations where ranks are constant, with generic constructions invariant under relabelling.

## 1. Using the actual span also at full third rank

The following inequalities hold for \(c>L\), with \(n=r+H\) and vertical shadow notation as in the dependencies:
\[
 \Delta\le hm/c,\qquad H\le rm/(c-L),\qquad
 g_{\delta+1}(n)-n\le LH.                                      \tag{1}
\]
For \(p<c\), \(H=E-p\) by the contact lift. Movement gives
\((c-w)(H-m)+\nu+\sigma+w\Delta\le hm\) and \(H-m\ge j+\Delta\), proving the first two bounds. The vertical shadow gives
\[
 g_{\delta+1}(n)-n\le wH-(\nu+rw-cp)-rj\le LH
\]
since \(\nu+rw-cp=\nu+hp-rs\) is a dimension.

For \(p=c\), movement gives \(hm\ge\nu+\sigma+c\Delta\). The radial span used in the shadow proof contains the original \(r\) independent radials and, modulo them, the derivatives in **all** \(J_i\) directions. Thus use \(n=r+H\), not merely \(r\), in the vertical shadow bound
\[
 \nu+r(2w+j)+sn+g_{\delta+1}(n)-n\le p(N-p+c).
\]
With \(p=c\) it gives \(g_{\delta+1}(n)-n\le rm-\nu-\sigma-sH\). The left side is nonnegative, \(s=c-w\ge c-L\), and \(rm-\nu-\sigma=\dim\sum_i F_i\otimes J_i\le cH\) by the exact contact identity. These prove (1). In either case if \(\delta\ge1\) and \(\binom{\delta+z}z\ge n\) then
\[
              \delta n/(z+1)\le g_{\delta+1}(n)-n.                \tag{2}
\]
This is the normalized monomial growth estimate of CONTACT_SHADOW.md.

## 2. A plane-valued dual test

Let \(V_i\subset U_i\) be relabelling-equivariant subspaces in the generic family, of common dimension \(M\ge1\), contained in \(S\) after projection. Take either \(v=L\), or \(v=b-1\) if these subspaces are pure second-factor directions. In the mixed case assume \(1\le t\le a-M\); in the pure case \(1\le t\le a\) suffices. Set
\[
 e=tM-H>0,\qquad R_0=r-t,\qquad
 K=\min\{k'\in[1,a]\cap\mathbb Z:k'(a+b-k')>R_0\}.
\]
Whenever \(R_0\ge e\) and \(2K(R_0-e+1)>eN+(e-1)R_0\), we have
\[
        e(E-H)\le tM(v-M),\quad
        e(E-H-v+M)\le H(v-M).                                 \tag{3}
\]
The two displayed inequalities are equivalent. One may also choose generic subplanes in a given equivariant family by using the associated product of Grassmann bundles, which remains irreducible.

To prove this, select \(t\) marks. Take bases of the \(V_i\) in Grassmann charts and lift their vectors to \(X=\dot x\otimes y_i+x_i\otimes\dot y\) by projective charts. These \(tM\) vectors are independent modulo the selected radials. For the mixed case, fix a selected \(i\). In \(A/\langle x_i\rangle\), any basis made of other marks contains at least \(a-1-M\) members independent modulo the first projection of \(V_i\), by its dimension. Some \(t-1\) other marks therefore span a space disjoint from that projection. By relabelling symmetry fixing \(i\) on an irreducible family the same holds generically for any prescribed \(t-1\) other marks: this is the open maximal-rank condition for the combined span on the generic projection-rank stratum. The same argument works on the second side. Project any putative relation modulo the selected first factors. Independence of the selected second factors forces every first velocity of the combined vectors at the individual marks into the selected first span, hence zero projectively by disjointness. Transposing proves the same for second velocities, giving independence. In the pure case it suffices to use independence of the selected first factors directly and work modulo the selected radials.

The projected vectors have rank at most \(H\), so take a generic \(e\)-plane of their relations, represented by a row basis \(Z\) in a Grassmann chart. There are unique coefficients \(u_j\in\mathbb C^e\) giving the \(e\) equations
\[
                     ZX=\sum_{j=1}^r u_j\otimes R_j .
\]
Here \(X\) denotes the list of \(tM\) lifted vectors. The old coefficients \(j>t\) have row rank \(e\) by the independence modulo selected radials. Every \(e\) of the old columns are independent: some such subset works, and permutations of the old marks preserve the property on the irreducible Grassmann bundle of chosen relation planes over the constant-rank open. Thus the **uniform** auxiliary submersion from DUAL_SUBMERSION.md applies, even though these coefficients can depend on all the marks.

In the incidence dimension count, allow arbitrary \(r\) projective pairs, the \(t\) selected Grassmann parameters in spaces of dimension \(v\), a relation plane in \(\mathrm{Gr}(e,tM)\), and all \(r\) affine coefficient vectors. The equations have surjective differential by varying only old pairs and old coefficients. Thus the local dimension is
\(rL+tM(v-M)+eH+er-eN\).
Dominance over the pair configurations gives (3). In particular neither the positions of the \(J_i\) in the tangent spaces nor the coefficients of the old labels are being assumed independent.

## 3. Uniform bounds in (A)

We have \(N\le1.1a^2,\ 1.998a\le L\le2.1a,\ r>.979N\), and
\[
 \Delta\le .011a m,\qquad
 H\le1.023\,Em/L.
\]
Indeed \(r/c=(E+\sigma/c)/L\) with \(\sigma/c<1.021,\ E\ge L\ge1998\), and \(c/(c-L)\le1/.979\). For every \(t\le a,\ 1\le e\le .75a\), the auxiliary submersion condition holds: \(R_0>.978N,\ R_0-e+1>.977N,\ K>.84a\), the latter since \((a-k')(b-k')\ge .0256N\) for \(k'\le .84a\). Thus the left side of its test exceeds \(2(.84)(.977)aN>1.5aN\).

First \(m<.17a\). Otherwise using \((L-2k)^2=(b-a)^2+4\Delta\) gives
\[
 \delta/m\ge 1-\sqrt{(.1/.17)^2+.044/.17}>.22.
\]
Then \(\delta>.0374a\), so \(\binom{\delta+6}{6}\ge\delta^6/720>1.1a^2\ge n\) for \(a\ge1000\). But (1) and (2) imply \(.22rm/7<LH\le (2.1/97.9)rm\), impossible. Consequently \(H<.088 E\).

If \(E\ge2L\), apply (3) with \(V_i=J_i,\ M=m,\ t=\lceil(H+.5a)/m\rceil\). Here \(.5a\le e<.67a\), and \(t\le r/(c-L)+.5a+1\le .5123a<a-m\). Thus
\[
 .5a(.412E)\le e(E-H-L+m)\le H(L-m)\le 1.023 E m< .174aE,
\]
a contradiction.

## 4. Small deficits and the pure second-factor test

We now have \(E<2L<c\), so \(H=E-p\), and \(H<2.046m<.348a\). Also \(\Delta\le hm/c<1.002m\) since \(r/c<2+1.021/L\). If \(\delta\ge4\), take \(z=\lceil(24n)^{1/4}\rceil\) in (2). Then \(z+1\le2.34\sqrt a\) and
\[
  \delta\le (z+1)LH/n<
  \frac{2.34\cdot2.1\cdot2.046}{.979\sqrt a}\,m<.33m .
\]
If \(m\ge6\), we always have \(\delta\le m/2\). The subspace of \(B_i\) lying in the full Hessian kernel has dimension \(L-2k-\lambda=m-\delta\), and lies in \(J_i\). Its first projection has dimension at most \(a-1-k\le\sqrt{\Delta}\), since the full Hessian pairs the first and second velocities by \(F_i\). Thus pure second-factor directions in \(J_i\) have dimension at least \(m-\delta-\sqrt{1.002m}>0\). Choose one generic line there per mark.

Use (3) with \(M=1,\ v=b-1,\ t=H+\lceil.63a\rceil<a\). Here \(e\le .631a\), so
\[
 .63a(.652a)< e(E-H-b+2)\le H(b-2)< .348(1.1)a^2,
\]
again impossible.

Hence \(m\le5,\ H\le10\). A general true left relation has nonzero projected labels of span \(1\le q\le H\). Apply the ordinary dual line test of DUAL_SUBMERSION.md with \(t=\lfloor .7a\rfloor,\ e=t-q\), valid by the auxiliary estimate above. Then
\[
       d\le q+(qL-t)/(t-q)\le q(1+2.1/.689)<41.
\]
Since \(hE=rd+\sigma,\ \sigma<L+c<2r\), we have \(h/r<43/E,\ c-w>.96r\). Thus
\[
          0\le H-m< hm/(c-w)< 215/(.96E)<1 .
\]
So \(H=m\), hence \(j=\Delta=0\) and \(s=d\). Consequently \(K_i\subseteq P\) for every mark, and \(0\ne S=P^\perp\subseteq\bigcap_i K_i^\perp\), contradicting COMMON_TANGENT.md since \(r>5L+11\) and \(d\ge1\).

This excludes a generic defect in (A). A nonzero full \(abc\)-row minor of the ordinary three-arm tangent matrix has total degree at most \(2abc\) in the factor coordinates. Interpolation on \(\{0,\ldots,2abc\}\) in each coordinate yields an integer witness. This last step uses the full tangent matrix, not just a local rank test. No assertion of a Lean check or a general proof outside (A) is made.
