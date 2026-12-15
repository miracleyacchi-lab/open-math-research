# Whole fixed higher layers from actual transpose jets and the sharp radial excess

**M.** Fix an integer \(q\ge2\) and \(\varepsilon>0\). Write
\[
 Q=E/L,\quad \beta=b/a^2,\quad
 \beta_q=\min\!\left(\frac{3+\sqrt5}{2(q+1)},\frac1{q-1}\right).
\]
For sufficiently large \(a\) depending only on \(q,\varepsilon\), strict rectangular H3 holds whenever \(q\le Q\le q+1\) and \(\beta\le\beta_q-\varepsilon\). For \(q=2\) this covers the entire ratio-layer \(2L\le E\le3L\) through \(b\le((3+\sqrt5)/6-\varepsilon)a^2\), not just a neighborhood of \(E=2L\). For \(q\ge3\), \(\beta_q=1/(q-1)\). This is not a bound uniform in an unbounded \(q\), and not unrestricted H3.

Use the setup and exact radial identities of the pinned G62 first-layer and exact-excess manuscripts cited in DEPENDENCIES.md, and the two actual interpolation lemmas of INTEGRAL_PART_PENCILS.md. All genericity takes place over \(\mathbb C\). As throughout, a genuine full ordinary tangent minor yields the prescribed integer-grid witness.

## Actual pair and frame bounds

We can assume \(\beta>\beta_0=1/[1000(q+1)]\). Otherwise \(c/(ab)>1/(2(q+1))\) for large \(a\) by the floor formula, so \(ac/b^2>500\) and the pinned MIXED_HESSIAN theorem applies directly, since \(E\ge2L\). Thus \(\beta\) stays in a fixed compact positive interval. Then \(c>E\) for large \(a\), and a hypothetical generic defect necessarily has \(p<c\). The notation is as in G62: \(m=\dim J_i>0,\ H=\dim\sum J_i=E-p,\ u_c=H-m,\ s=d-u_c+j,\ w=p-s>0,\ d=E-L\), and \(w+j=L-m\). We have \(u_c<C_w(Q-1)m\), \(C_w=c/(c-w)=1+O_q(1/a)\), and \(s>(Q-1)w/(c/(c-L))\).

Two distinct own kernels now satisfy \(\dim(K_i\cap K_j)=E-2L+2\); their simultaneous singularity is an \((a-2)\)-by-\((b-2)\) matrix condition with \(r-2\) generic other radial cuts. The first evaluation on \(P_i\) at any old \(x_j\) has kernel dimension at most \((a-2)+(E-2L+2)\): on the kernel the map \(G\mapsto Gy_j\) has target dimension at most \(a-2\), and residual kernel contained in \(K_i\cap K_j\). Thus an actual generic \(e_f\)-plane in \(P_i\) has injective first evaluation at every old mark for
\[
 e_f=s-(a-2)-(E-2L+2)=L-u_c+j-a
\]
whenever this is positive. As in G62 §2, if all \(G\in P_i\) have restriction rank \(\le k\) on \(X_2=\pi_2 J_i\), old-pair incidence gives
\[
 (A-k)(n_2-k)\le d-e_f+n_2(B-n_2)/e_f,\qquad n_2=\dim X_2. \tag{1}
\]
This uses actual injective evaluations, not a general model of \(K_i\). Also \(n_2=(1-O_q(1/a))m\): take \(t_0=\lfloor\beta_0 a\rfloor\) generic independent second marks. Their pure first arms modulo own radials form a direct sum after all radial quotients, because the \(r-t_0\) other generic radial projections are independent in dimensions \(a(b-t_0)\), using \(t_0(a-1)\le E\). Hence \(t_0(m-n_2)\le H\le(q+1+O_q(1/a))m\).

An actual restriction rank \(h_2\) gives the single normalized transpose component of G62, via \(\dot G y_i=-G\dot y_i\). In particular for \(h_2\ge .9a\) its sharp lex gain is \((h_2-O_q(1))r/4\), and for \(h_2\ge .49a\) the plain degree-four gain \(h_2 r/5\) holds. The exact upper excess for these gains is
\[
 wH-\dim\mathcal U_J,\qquad
 \dim\mathcal U_J=\nu+\sigma-rm+cH.                        \tag{2}
\]
We may always weaken this upper excess to \(wH\).

## Small contacts via actual multiple-line correction

First exclude \(m\le C_q a\), for any fixed \(C_q\). If \(u_c=0\), use pinned COMMON_TANGENT. Otherwise take \(M=\min(m,M_0)\), with a sufficiently large fixed integer \(M_0\) depending on \(q,C_q\), e.g. \(M_0=\lceil100(q+1)^2(C_q+1)\rceil\). Choose a common general plane \(V\subset\sum J_i\) of dimension \(u_c+M\). Each \(V\cap J_i\) is an actual \(M\)-plane, equivariantly over relabeling. Let
\[
 t=\left\lfloor\frac{(u_c+M)p}{M s}\right\rfloor+1.
\]
Since \(p\le E\), \(s=d-O_q(m)\), \(u_c=O_q(m)\), this has \(t+M<a\) for sufficiently large \(a\) (if \(m<M_0\), \(t=O_q(1)\); otherwise the large fixed \(M_0\) bounds \(t/a\) away from one). Also \(tM=O_{q,C_q}(a)\). The \(tM\) actual selected lifts are independent modulo their selected radials by CONTACT_PLANES §2, which needs only \(t+M\le a\) and does not require any first projection to be nonzero.

As \(tMs>(u_c+M)p\), there is a nonzero tensor relation with its \(tM\) coefficient forms in the selected \(P_i\)'s whose projected tangent sum vanishes. EXACT_RADIAL_KERNEL (8)–(9) applies to the sum of all these terms, so the outside old coefficients lie in their actual \(P_j\)'s. At least one is nonzero by selected-lift independence and their span dimension \(e\) is at most \(tM\). Generic choice in constant-rank relation bundles preserves old-label symmetry, so the outside nonzero coefficients form the actual symmetric tuple required by LONG_RADIAL's sequential inequality. In that inequality \(R_0=r-t,\ e=O_{q,C_q}(a)\), \(q_{\rm old}\le e+a=O_{q,C_q}(a)\), and the old ordinary rank floor exceeds \(.99a\) for large \(a\), since \((a-.99a)(b-.99a)>E+t=O_q(b)\). The left side is asymptotic from below to at least \(.49a^2 b\); the right is at most \((E+t+a)q_{\rm old}+a e^2/4=O_{q,C_q}(ab+a^3)=o(a^2 b)\). Contradiction. This removes the small-contact gap without relying on the auxiliary rank-\(e\le a\) condition.

Now choose \(C_q=100(q+1)^2\) and \(x_*=[100(q+1)]^{-1}\). For \(C_q a<m\le x_*b\), one has \(e_f>.98b\) for large \(a\), because \(u_c\le(q+O_q(1/a))m\). The right of (1) is at most \((q+O_q(1/a))b+3m+a\). Taking \(k=\lfloor a/2\rfloor\) would give \((A-k)(n_2-k)>.24 a m\), exceeding that bound since \(m>C_q a\), \(b\le a^2\). Thus \(h_2>.49a\). Its degree-four gain exceeds \(.098a r\), while \(wH\le (q+1+o(1))x_*b^2\le (.01+o(1))a^2b\), contradiction.

## Pure ratio interpolation across the entire fixed layer

It remains \(m>x_*b\). If \(n_1\ge\gamma a\) for fixed \(\gamma>0\), the G62 first-side aggregate gives an immediate contradiction: the small frame \(s_0=\min(s,\lfloor A/3\rfloor,\lfloor B/(2A)\rfloor)\) has at least \(.95s_0 n_1\) first jet rank, and \(s_0\ge c_q a\,w/L\) by \(s>(Q-1)w/(c/(c-L))\) and \(\beta\ge\beta_0\). Degree eight suffices, and the resulting gain divided by \(wm\) tends to infinity. Assume henceforth \(n_1<\gamma a\), where \(\gamma\) will be small depending on \(q,\varepsilon\).

Let \(u=Q-q\in[0,1]\), \(\tau=d/a^2=\beta(q+u-1)+O_q(1/a)\), \(v=E/B=Q+O_q(1/a)\), and
\[
 \zeta=\frac{\beta\min(u,1-u)}{q+u}.
\]
There is an actual pure-arm ratio \(v'=t_{\rm arm}/e_{\rm arm}\le v\) for which \(H\ge v'(m-n_1)\) and
\[
 \frac ba(v-v')\le\beta\min(u,1-u)+O_q(a^{-1}),\qquad
 c(v-v')/a^2\le\zeta+O_q(a^{-1}).                          \tag{3}
\]
To see this when \(v\le q+1\), take the lower Farey approximant \(s/e\) to \(v-q\) at order \(a-2q\) and use the true \(qe+s\) arm lemma; \(e,s=O(a)\), \(qe+s\le b\), and the lower approximant is nonzero since \(v-q\ge qA/B>1/(a-2q)\) for large \(a\). At an exact Farey point the gap vanishes. If both bounding endpoints are proper, let \(h\) be the smaller denominator. The raw gap is at most \(1/(hH')\) with \(h+H'>a-2q\). Uniformly \(a/(hH')\le1/h+O_q(a^{-1})\) (and \(O(a^{-1})\) if \(h>a/2\)); a proper endpoint \(g/h\) has \(1/h\le\min(g/h,1-g/h)\). The endpoints and \(u\) differ by \(O_q(1/a)\), proving the first bound. If the upper endpoint is \(1\), then \(\delta=(q+1)B-E=O_q(a)\), and use the actual lower \((q+1)e-1\) pencil for normalized gap \(O_q(a^{-1})\). If \(v>q+1\), its excess \(\Delta=E-(q+1)B\) is \(O_q(a)\); use the actual \((q+1)e+1\) pencil with \(e=\lceil B/\Delta\rceil\) for \(\Delta\ge q+2\). It fits \(t_{\rm arm}\le b\) for large \(a\), and its gap is \(O_q(a^{-2})\). At \(0<\Delta<q+2\) use exact slope \(q+1\) via \(qe+s\) with \(e=s=1\). All endpoints then give (3), whose second bound follows from \(c/(ab)=1/Q+O_q(1/a)\).

## Exact excess contradicts the hard case

Write \(x=m/b\). The normalized projection estimate from (3) and G62's exact movement retaining \(w\) gives
\[
 1-\tau(1-x)-\zeta\le\gamma/x+O_q(a^{-1}).
\]
Indeed the baseline projection \(A/L\), multiplied by \(b/a\), is \(1+O_q(a^{-1})\); the normalized movement loss is at most \(\tau w/L+O_q(a^{-1})\le\tau(1-x)+O_q(a^{-1})\), and the ratio loss is at most \(\zeta+O_q(a^{-1})\) because \(H/m\le Q+O_q(a^{-1})\). Since \(x>x_*\), \(u+\zeta/\beta\le1\) gives
\[
 (Q-1)x \le q-1/\beta+O_q(\gamma)+O_q(a^{-1}) <1-\eta_q
\]
after choosing fixed \(\gamma>0\) sufficiently small and then \(a\) large, for some \(\eta_q>0\) depending on \(q,\varepsilon\) (use \(\beta\le1/(q-1)-\varepsilon\)). Hence \(e_f\gg_{q,\varepsilon} b\). The right side of (1) is \(O_{q,\varepsilon}(b)\), while at \(k=\lfloor(1-\gamma)a\rfloor\) its left side exceeds \(\gamma^2 am/4\). As \(m>x_*b\), an actual form has \(h_2>(1-\gamma)a\).

Keeping (2) exactly and inserting \(u_c\ge v'(m-n_1)-m\) yields
\[
 wH-\dim\mathcal U_J
 \le (r-cv'+wv')m+(c-w)v'n_1.
\]
As in G62 exact-excess manuscript, \((r-cv')/a^2\le-1+\zeta+O_q(a^{-1})\) by (3), and \(wv'/a^2\le \beta Q(1-x)+O_q(a^{-1})\). Thus its normalized upper bound after dividing by \(a^2b\) is
\[
      x[K(1-x)-1+\zeta]+O_q(\gamma)+o(1),\qquad K=\beta(q+u).
\]
For all \(x\ge0\) the first term is at most \([\max(0,K+\zeta-1)]^2/(4K)\). The function \((K+\zeta-1)/\sqrt K\) is increasing in \(u\in[0,1]\). On \([0,1/2]\) this follows from \(K+1-\zeta+2K\zeta'/\beta>0\). On \([1/2,1]\) that expression equals \(1+\beta[(q+u)-(2q+3-u)/(q+u)]\); it is increasing and its lowest possible value at \(q=2,u=1/2\) is \(1-.1\beta>0\). Thus the model upper bound is at most
\[
   \frac{[\max(0,\beta(q+1)-1)]^2}{4\beta(q+1)} <\frac14
\]
with a fixed uniform positive gap over \(\beta\in[\beta_0,\beta_q-\varepsilon]\), since \(\beta(q+1)<(3+\sqrt5)/2\). The sharp single-component lex gain from G62 exact-excess manuscript, by the same degree-four minimum-index argument (here \(N=O_q(a^3)\)), instead gives lower bound \((1-\gamma)/4+o(1)\). Choose \(\gamma\) small relative to the gap, and then \(a\) large. This contradiction ends the proof. No finite experiment or official checker claim is part of it.
