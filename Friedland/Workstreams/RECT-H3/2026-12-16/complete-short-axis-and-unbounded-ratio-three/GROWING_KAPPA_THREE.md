# All sufficiently high ratio layers up to coefficient three

**M.** In strict rectangular H3 write \(Q=E/L\), \(N=ab\), and \(\kappa=Qb/a^2\). For every fixed \(0<\varepsilon<1\) there exist \(Q_0(\varepsilon)\) and \(a_0(\varepsilon)\) such that the actual critical tangent map is onto whenever
\[
                     a\ge a_0(\varepsilon),\qquad Q\ge Q_0(\varepsilon),\qquad \kappa\le3-\varepsilon .
\]
There is **no upper bound on \(Q\)** and no permitted-support-rank restriction, including at \(p=c\). This is not a statement for \(\kappa>3-\varepsilon\) or a complete H3 proof.

## 1. Uniform setting

For \(Q\ge100\sqrt a\), apply the archived all-third-axis quadratic-aspect theorem: \(X=b/a=\kappa a/Q\le .03\sqrt a\), so \(700X^2\le a\) and \(3120X\le a\) for sufficiently large \(a\). Thus assume \(Q\le100\sqrt a\). Use the exact bounds
\[
 \frac{ab}{Q+1/L}-L<c\le \frac{ab}Q-L,\quad
 r=(1-O(Q/a))ab,\quad L=(1+O(Q/a))b
\]
in the remaining compact coefficient range. The first display follows from the floor for \(E\); for \(\kappa\le1/500\) it gives \(ac/b^2>200\) for large \(a\), and the archived MIXED_HESSIAN theorem applies directly since \(Q\ge2\). Thus we may use \(1/500\le\kappa\le3-\varepsilon\), and then \(b/a\to\infty\), \(c/L\to\infty\), \(r/(ab)\to1\), all uniformly. In what follows \(A=a-1,B=b-1,d=E-L\); notation \(m,H,j,p,s,w\) is that of the literal common-contact argument.

Suppose a generic defect. It has \(m>0,w>0\). With \(S=\sum J_i,\ H=\dim S,\ Z=S^\perp\), take the actual equivariant subspace from LINEAR_Q: for \(p<c\), \(Z=P\) and \(H=E-p\); for \(p=c\), \(s=c-w>1\) since \(c>L\), so the full-support refinement gives \(\sum B_i=\sum J_i\). In both cases \(B_i=Z^\perp\cap K_i^\perp\), \(s_Z=\dim(Z\cap K_i)=E-H-w\). The exact contact upper bounds give
\[
 H\le(1+O(Q/a))Qm,\qquad
 \dim\mathcal M-s(r+H)\le rm-(c-w)H-\nu-\sigma\le wH.       \tag{1}
\]
For \(p<c\) subtract \(s(r+H)\) from \(rs+pH-\dim\mathcal U_J\), and use \(\dim\mathcal U_J=\nu+\sigma+cH-rm\). For \(p=c\), use \(cN-\nu-r(2w+j)\) from the fixed-input shadow bound; since \(s=c-w\), \(w+j=L-m\), subtraction gives the same middle term. The final inequality follows in both cases from the exact contact-span identity \(rm-\nu-\sigma=\dim\sum_i F_i\otimes J_i\le pH\le cH\). The bound on \(H\) follows since the genuine baseline already gives \(\dim\mathcal M\ge s(r+H)\), hence \(H\le rm/(c-w)\), and \(r/c=Q+O(1/L+1/c)\), \(L/c=O(Q/a)\). The baseline only needs that the span of actual radial germs includes the original \(r\) independent radials and their first derivatives spanning \(S\) modulo them, so it also holds at full support.

Each nonzero own form has matrix rank at least \(k_0=a-O(Q)\) in its \(A\times B\) quotient. Indeed \(R=r-1=AB-d\) generic projected radial marks impose one condition each on any fixed nonzero form, and ranks \(k\) with \((A-k)(B-k)>d\) cannot occur by the rank-locus parameter count. Here \(B/a\to\infty,\ d=(Q-1)L=O(Qb)\). In particular a generic \(F_i\in P_i\) has rank at least \(k_0\). Also \(s\gg Q a\) for \(p<c\), with an absolute factor: exact movement gives \(u_c=H-m< c(Q-1)m/(c-w)\) and \(s=d-u_c+j\), so
\[
 s>(Q-1)(1-O(Q/a))w+Qj .
\]
The Hessian on the pair tangent has rank \(2\operatorname{rank}F_i\) and its restriction to codimension \(w\) has rank \(j\ge 2k_0-2w\). Inserting either \(w\ge k_0/2\) or \(j\ge k_0\) proves the claim. For \(p=c\), \(s\ge c-L\gg a\) since \(c\gg b\gg a\). Thus for all these formats \(s\) is larger than \(a\) once \(Q_0\) and \(a_0\) are chosen sufficiently large.

## 2. Small contacts, with genuine moving subspace

Fix a large constant \(C\) to be chosen. If \(m\le Ca\), use the actual plane selection in LINEAR_Q with scalar nullity \(4m\) in place of its larger cutoff. Indeed \(s_Z=E-H-w=(1-o(1))Qb\) here (the \(1/Q\) error in \(w/E\) is made small by \(Q_0\)), \(H\le(1+o(1))Qm\), so \(4m\,s_Z>H w\). Select \(a\) labels with a total of \(H+4m\) directions distributed among their actual \(B_i\); their total available is \(a(m+j)\ge H+4m\). Each local dimension is \(O_C(Q+1)\le b-a\) for large \(a\). The selected-plane genericity argument in LINEAR_Q therefore makes their actual tangent lifts independent modulo selected radials. Select a projected basis plus \(4m\) other vectors. Their ordinary scalar nullity is \(4m\); the dimension comparison gives a nonzero tensor relation with coefficients in the corresponding \(Z_i\), because \(\dim Z-s_Z=w\). Moving-subspace radial correction places outside coefficients in their actual \(K_i\); some is nonzero by selected-lift independence, and the outside span dimension is at most \(4m=O_C(a)\) by scalar nullity, not order \(Qm\). Generic relabeling gives the actual symmetric tuple used in the sequential incidence theorem. For \(R_0=r-a\) it has \(q_{\rm old}=f+z=O_C(a)\), matrix rank \(a-O(Q)\) by the same generic radial count, and \(N-R_0=E+a=O(a^2)\). The left side in LONG_RADIAL (3) is \((1/2-o(1))a^2 b\), while the right side is at most \((E+2a)q_{\rm old}+a e^2/4=O_C(a^3)\). Since \(b/a\to\infty\), this is impossible. This argument uses the full-support moving \(Z\) when needed and does not infer a conjecture from an abstract coefficient tuple.

## 3. Large contacts give almost a transpose jets

Take \(m>Ca\). For a small fixed \(\lambda>0\), \(e_0=\lfloor(1-\lambda)a\rfloor\). A generic \(e_0\)-plane of \(P_i\) evaluates injectively at every outside old first mark. To see this, if a positive kernel dimension \(\ell\) occurs generically then it occurs for every outside mark by symmetry. For a fixed frame space, a projective line witness \([G]\) in the evaluation kernel forces codimension at least \(k_0\) on the first mark. Count at most \(e_0-1\) choices for that witness and subtract its fiber dimension \(\ell-1\); the second mark has to annihilate the \(e_0-\ell\) dimensional evaluated image. Thus each old pair costs at least \(k_0\) total, even on this coupled stratum. The space of frames costs at most \(e_0AB<k_0(r-1)\) (fixed \(\lambda\), \(Q/a=o(1)\)), contradicting dominance of the generic original pairs. This argument only uses actual old evaluations.

Put \(n_2=\dim\pi_2J_i\). Select \(\lfloor a/1000\rfloor\) actual generic independent second marks. Their full pure-first arms are direct modulo radial pairs except their own lines, because their dimension after quotienting by the remaining generic radials follows from \(\lfloor a/1000\rfloor(a-1)\le E\) exactly as in G62. Thus \(n_2\ge(1-O(Q/a))m\). The transpose frame inequality (ordered frame and rank-stratum count with injective evaluations) applies with \(e_0\):
\[
 (A-k)(n_2-k)\le d-e_0+n_2(B-n_2)/e_0,
\]
where \(k\) is maximum restriction rank of an actual form on the second projection. The right divided by \(am\) is at most \(4/C+O(1/Q_0)\), using \(d=O(a^2)\). If \(k\le(1-\theta)a\) for fixed \(\theta>0\), its left divided by \(am\) is at least \(\theta/2\) for \(C\) and \(a\) large. Choose \(C,Q_0\) accordingly. We get \(k>(1-\theta)a\), which supplies the same number of independent leading variables in a **single** actual normalized frame component by \(\dot G y_i=-G\dot y_i\).

A direct lex count now uses degree **three** instead of four. With \(\rho=k+1\) including the homogenizing variable, a lex segment of \(n\le N\le 3a^3/Q\) monomials can be computed in degree three for large \(Q_0\). Each of its terms contains one of the first \(J_*=\lceil 40a/Q\rceil\) variables: the first \(J_*\) smallest-index buckets each have \(\binom{\rho-i+2}{2}\) terms, and their total exceeds \(N\), since \(\rho\ge .9a,\ J_*\le .1a\) for large \(Q_0\). In each bucket remove one copy of its least-index variable and take the degree-two upper shadow using variables of index at least that variable. Restore the factor; different buckets' shadows remain disjoint, and the weighted argument gives each an excess ratio at least \((k-J_*)/3\). Then the same normalized-frame germ and successive radial quotients as G62 show that the left of (1) is at least \((k-J_*)r/3\), i.e. at least \(1/3-\theta/3-O(1/Q_0)-o(1)\) in units \(a^2b\). The lex-minimal comparison and degree homogenization are those of CONTACT_SHADOW, applied separately to groups of unused exponents. There is no assumption on how the radial dimensions distribute by label.

## 4. The exact excess excludes both first-projection branches

Fix small \(\gamma>0\). If \(n_1=\dim\pi_1J_i\ge\gamma a\), use the G62 actual first-side aggregate frame with \(s_0=\min(s,\lfloor A/3\rfloor,\lfloor B/(2A)\rfloor)\gg a/Q\). Its evaluation opens follow already from the \(e_0\)-frame argument, and the first restriction jet rank is at least \(.95s_0 n_1\), since \(2d/(n_1B)+2A/(s_0B)=o(1)\). Its useful components have order \(a\) independent variables so degree eight suffices. The resulting lower excess \(\gg s_0 n_1 r\) exceeds \(wH=O(Qb^2)\) by a factor tending to infinity, of order at least \(\gamma a/(\kappa Q)\).

Otherwise \(n_1<\gamma a\). Use the actual integral-part pencil from the pinned G63 packet. With \(v=E/B,\ k'=\lfloor v\rfloor\), choose \(e'=\min(\lfloor b/(k'+1)\rfloor,a-2k')\) and \(i=\lfloor e'(v-k')\rfloor\). Here \(e'\gg a\) with constant depending on the fixed coefficient lower bound and \(100\), since \(Q\le100\sqrt a\) and \(b/(k'+1)\gg a^2/Q^2\). The choice \(t_{\rm arm}=k'e'+i\le b<r\) gives \(v'=t_{\rm arm}/e'\le v\), gap \(<1/e'\), and satisfies the actual budget. If \(i=0\), use the same construction as \((k'-1)e'+e'\), which satisfies the stronger size condition already imposed. Thus \(H\ge v'(m-n_1)\) and
\[
 c(v-v')/a^2=O(1/Q^2+1/a).
\]
The last estimate follows from \(c/(ab)=Q^{-1}(1-O(Q/a))\) and the two floors bounding \(1/e'\). Use the exact middle term of (1) and \(c>w\):
\[
 \dim\mathcal M-s(r+H)
 \le(r-cv'+wv')m+(c-w)v'n_1.
\]
In units \(a^2b\), write \(x=m/b\). We have \(r-cv=-a^2+O(Qa)\) by \(rL-cE=\sigma\), \(wv'/a^2\le\kappa(1-x)+O(Q/a)\) by \(w\le L-m\), and the last term is \(O(\gamma)\) since \(c v'=O(ab)\). Therefore the upper excess is
\[
 x[\kappa(1-x)-1]+O(\gamma+1/Q_0^2)+o(1)
 \ \le\  [\max(0,\kappa-1)]^2/(4\kappa)+O(\gamma+1/Q_0^2)+o(1).
\]
The model maximum is uniformly below \(1/3\) for \(\kappa\le3-\varepsilon\), since \((3-1)^2/(4\cdot3)=1/3\) and the function increases for \(\kappa\ge1\). Choose \(\theta,\gamma\) small, \(C,Q_0\) large, then \(a\) large. This contradicts the actual transpose lower excess. All cases are excluded, and the nonzero full-size literal determinant has degree at most \(2abc\), giving the official bounded integer grid.
