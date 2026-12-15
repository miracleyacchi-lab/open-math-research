# Mixed Hessian rectangles and an all-rank cutoff without a separate aspect gate

Use the strict rectangular H3 setup and put
\[
 N=ab,\quad A=a-1,\ B=b-1,\ L=A+B,\quad r=\lceil abc/(L+c)\rceil,
 \quad E=N-r,\quad d=E-L,\quad Q=E/L,\quad X=b/a.
\]
All arguments are over \(\mathbb C\). At 87ed16838845c370305013c0afba42c1686cc25d under Friedland/Workstreams/RECT-H3/2026-12-15 the inputs are uniform-high-rank-contact/{LIFTS,PROOF}.md, non-equality-routing-and-bounded-obstructions/{CONTACT_REFINEMENTS,DUAL_SUBMERSION}.md, contact-planes-and-global-negative-peeling/CONTACT_PLANES.md and bounded-gale-closure-and-extended-negative-routing/FRACTIONAL_PURE_ARM.md. The variable \(Q\) here is a scalar.

**Theorem.** For all strict dimensions satisfying
\[
                        c\ge 200 b^2/a,\qquad E\ge 2L
\]
the ordinary tangent sum is surjective, hence the required integer-grid witness exists. No additional growth bound on \(b/a\), upper bound on the Gale rank, or bound \(k<a-1\) is assumed. In particular a hypothetical **full** Gale support \(p=c\) is excluded under the first inequality alone: \(c>2L\), and \(E-p\ge H\ge m>0\) for a hypothetical defect. This is a sufficient region, not a solution of all formats.

## A mixed-rectangle test independent of the numerical gates

Use the generic defect notation \(P_i=P\cap K_i,\ s=\dim P_i,\ w=p-s,\ B_i=K_i^\perp\cap P^\perp,\ J_i=\operatorname{rad}(H_{F_i}|_{B_i}),\ j=\dim B_i-\dim J_i,\ m=\dim J_i=L-w-j,\ H=\dim\sum J_i\). Put \(D=H\) except that \(D=E-p\) when \(p=c,\ s=1\). Write \(n_1,n_2\) for the dimensions of the two projections of \(J_i\) to the two projective pair velocities.

For positive integers \(x,y\) with \(x\le n_1,\ x+y\le n_2\), define
\[
 R=r-1,\quad K_0=\min\{q\ge1:q(L-q)>R\}.
\]
Then for every \(1\le e\le R\) with
\[
 e\le xy-D+m+j,\qquad
 2K_0(R-e+1)>eAB+(e-1)R
\]
one necessarily has
\[
                   e(d-D+m+j)\le(x+y)(L-m).                 \tag{M}
\]
The two projection axes may be exchanged.

**Step 1. A fixed Hessian restriction.** In \(W\) take \(Z=P\) if \(p<c\) or \(s=1\), and otherwise \(Z=(\sum J_i)^\perp\). Then \(\dim Z=E-D\). Its pair-derivative images agree with those of \(P\), since \(H=E-p\) when \(p<c\), and \(\sum B_i=\sum J_i\) for the enlargement by CONTACT_REFINEMENTS.md. Consequently \(Z_i=Z\cap K_i\) has dimension \(E-D-w=d-D+m+j\).

For every \(G\in Z_i\) its Hessian vanishes on \(J_i\times J_i\). For \(G\in P_i\) this follows from the common radical theorem. In the enlarged case \(p=c\), replace \(F_i\) in a basis of \(P\) by \(F_i+\epsilon G\), obtaining \(P'\subset Z\). The derivative images at all marks stay the same on a neighborhood of zero by openness and the image bound for \(Z\). In particular every \(B_i\) is unchanged. Take \(T'\) sending \(C\) to \(P'\) by this basis change composed with \(T\), using the original \(z_i\). Every other \(F_j\) extends locally to \(P'\cap K_j\) by constant rank, and we lift it by \((T')^{-1}\) to the new third label. This gives actual incidence points with the same pairs. The restricted Hessian \(H_{F_i+\epsilon G}|_{B_i}\) retains rank \(j\) on the generic open. The derivative of a constant-rank symmetric pencil vanishes on its kernel times its kernel, by taking the Schur complement of a nonsingular principal block at zero. This proves the assertion without assuming that the radical is stationary.

**Step 2. The symmetric products.** In \(J_i\) take general subspaces \(V_1,V_2\) of dimensions \(x,y\). In the own-pair quotients of sizes \(A,B\) the products
\[
       v_1\otimes u_2+u_1\otimes v_2,
       \qquad v=(v_1,v_2)\in V_1,\quad u=(u_1,u_2)\in V_2,
\]
span a space \(M\) of dimension \(xy\). Indeed the first projection is injective on \(V_1\), and the second is injective on \(V_1+V_2\) by the two gates. Quotient the second axis by the second projection of \(V_1\); this kills the second term and retains \(xy\) independent products. Every element of \(Z_i\) annihilates \(M\) by Step 1.

The remaining \(R\) old products in these quotients are generic and independent; let \(l\) be the dimension of their span intersected with \(M\). Their annihilator is \(K_i\) of dimension \(d=AB-R\). Hence
\[
                 d-xy+l\ge\dim Z_i=d-D+m+j,
                 \qquad l\ge xy-D+m+j.
\]

**Step 3. Incidence cost.** Choose a general \(e\)-plane in the \(l\)-plane of old coefficients whose product sums lie in \(M\). Every \(e\) old columns of its row basis are independent by permutation symmetry of the old labels: some are, and these generic choices in Grassmann bundles preserve irreducibility. In fixed Grassmann charts impose that the \(e\) sums vanish in the quotient by \(M\). Their differential in the old pairs and coefficients is surjective by the auxiliary submersion of DUAL_SUBMERSION.md in sizes \(A,B\), projected to the quotient. Passing from an arbitrary row basis to the Grassmann chart loses no image since basis changes differentiate to zero modulo \(M\) at a solution.

This gives \(e(AB-xy)\) independent equations. Besides the old pairs the two arbitrary planes of pair velocities cost \(x(L-x)+y(L-y)\) and the coefficient plane costs \(e(R-e)\). The incidence dominates the old pairs; the fiber has dimension at least \(x(m-x)+y(m-y)+e(l-e)\) by fixing the initial witness and varying all three auxiliary planes in their respective spaces on constant-rank opens. This count concerns the projected old pairs themselves; they are generic after quotient by the own label. Thus
\[
       e(AB-xy)\le (x+y)(L-m)+e(R-l).
\]
Substituting the Step 2 inequality proves (M).

## Applying (M)

Assume the numerical gates of the theorem and a generic defect. Put \(Y=Q-1\ge1\). Then
\[
 a\ge400X,\quad L\le2Xa,\quad Q\le a/(200X),\quad
 L/c\le .01/X,\quad r>.99N.
\]
Here \(a\ge400X\) follows from \(2\le Q\le N/c\); it is not an extra condition. One has \(w>0\) as otherwise the nonzero \(P\) kills all first marks separately. Also \(m\ge1\) by the true tangent dependence and \(D=H\) since \(c>2L\) forces \(s>1\) when \(p=c\).

By CONTACT_PLANES.md (1), \(H\le rm/(c-L)\). As \(r-cQ=\sigma/L,\ 0\le\sigma<L+c\) and \(L\ge 2a-2\),
\[
 H\le (1+.013/X)Qm.
\]
Indeed the ratio to \(Qm\) is bounded by \((1+1/(LQ)+1/(cQ))/(1-L/c)\), using \(a\ge400X\). Fractional pure-arm interpolation (5) and its transpose give
\[
              m-n_1\le(1+.020/X)(B/L)m,\qquad
              m-n_2\le(1+.020/X)(A/L)m.
\]
The transpose is valid since \(E/A<b\) as \(r>b\); the factor \(1/(1-2/b)\) is no larger than \(1/(1-2/a)\). It follows that \(n_1>.47m/X,\ n_2>.47m\), using \(A/L\ge.498/X,\ B/L\ge1/2\).

We also need the sharper bound
\[
                        d-H+m+j\ge .97Y(L-m).                \tag{5}
\]
For \(p<c\) movement gives \((c-w)(H-m)\le(r-c)m-\nu-\sigma\), and for \(p=c\) the vertical shadow gives \((c-w)H\le rm-\nu-\sigma\). Hence in both cases \((c-w)(H-m)\le cYm+wm\), because \(r=cQ+\sigma/L\) and \(m\le L\). Subtracting from \((c-w)d\) gives at least \(cY(L-m)-w(YL+m)\ge(c-2L)Y(L-m)\), using \(w\le L-m\) and \(Y\ge1\). This proves (5).

For the auxiliary tests below, the requisite submersion holds for \(t\le a,\ 1\le e\le.75a\) both with \(r-t\) old products of size \(a,b\) and with \(R=r-1\) of size \(A,B\). In both cases the old count is \(>.987N\), its value minus \(e-1\) exceeds \(.985N\), and the minimum rank parameter exceeds \(.8a\), since \(q\le.8a\) implies \(q(a+b-q)\le.96N\). Thus the test's left side exceeds \(1.576 aN\) and the right side is at most \(1.5aN\).

Suppose \(m\ge.15a\), and put
\[
 x=\lceil m/(5X)\rceil,\quad y=\lceil6 Q X\rceil,\quad
 e=\lceil\min(m,a)/2\rceil .
\]
We have \(m\ge60X\), so \(x\le.217m/X,\ y\le.03a+1\le.217m\). Therefore \(x\le n_1,\ x+y\le n_2\). Moreover
\[
 xy-H+m+j\ge 1.2 Qm-1.013 Qm + m>e.
\]
Thus (M) applies. But \(x+y\le .434m\) and also \(x+y\le .4a+.03a+2\le.435a\). Since \(L-m>0\), (5) and (M) would imply \(.485\min(m,a)\le x+y\), a contradiction.

Finally let \(m<.15a\). Then \(H<.077E\) by the preceding ratio and \(L\ge2a-2\). Use CONTACT_PLANES.md (3) with the full \(m\)-planes and \(t=\lceil(H+.5a)/m\rceil\). Indeed \(t\le1.013Q+.5a+1<.51a<a-m\), and \(e=tm-H\in[.5a,.65a)\). The inequality becomes
\[
       e(E-H-L+m)\le H(L-m),
\]
whose left side exceeds \(.5(.423)aE\), while the right side is below \(1.013(.15)aE\). This is impossible. The usual interpolation in each variable of a nonzero full tangent minor of degree at most \(2abc\) gives the integer witness on \(\{0,\ldots,2abc\}\). No claim of Lean or external verification is made.
