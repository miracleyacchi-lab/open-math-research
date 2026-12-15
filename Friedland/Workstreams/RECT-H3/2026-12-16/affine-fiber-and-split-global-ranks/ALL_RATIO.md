# Long third axis through coefficient 3+2 sqrt(2), without ratio-layer gates

**M, paper theorem.** Fix \(\varepsilon>0\), with nonempty conditions below. For all sufficiently large \(a\) depending only on \(\varepsilon\), every strict format with \(c>L\) and
\[
                  \kappa=\frac{Qb}{a^2}\le 3+2\sqrt2-\varepsilon,\qquad Q=E/L
\]
has full literal critical tangent rank. There is no lower or upper layer gate on \(Q\). In particular the previous coefficient-three barrier for unbounded \(Q\) is raised. This is not an assertion for \(\kappa\) arbitrarily large or for every small first dimension.

## 1. Shared setup and small contacts

Let \(K_*=3+2\sqrt2<6\). For \(Q\ge200\sqrt a\), \(b/a=\kappa a/Q\le .03\sqrt a\), so archived QUADRATIC_ASPECT applies (\(700(b/a)^2\le a,\ 3120b/a\le a\) for large \(a\)). Hence \(Q\le200\sqrt a\). The exact floor gives \(ab/(Q+1/L)-L<c\le ab/Q-L\), so \(c=(ab/Q)(1-O(Q/a)), r=(1-O(Q/a))ab\) in the working ranges. If \(Q\ge2,\ \kappa\le1/500\), the same bounds give \(ac>200b^2\) for large \(a\), and MIXED_HESSIAN applies. If \(1\le Q<2\) with \(\beta=b/a^2\le1.2\), use the archived first-layer theorem (the \(Q=1\) radial case is trivial). If \(1<Q\le1.05,\ \beta>1.2\), use the initial wide-strip theorem in G61 because \(d=E-L\le.05L<.4a^2\), \(a^2\le b=O(a^2)\). Thus assume
\[
 Q\in[1.05,200\sqrt a],\qquad \kappa\in[1/500,K_*-\varepsilon].
\]
In particular \(b/a\to\infty\), \(c/L\to\infty\) uniformly.

For a generic defect take the genuine contact notation \(m,H,w,j,p,s\) in G66. Use the actual \(Z=(\sum J_i)^\perp\) for both supports, with \(B_i=Z^\perp\cap K_i^\perp\) as in the pinned LINEAR_Q and full-support refinement. Both exact radial bounds in G66 give
\[
 \dim\mathcal M-s(r+H)\le rm-(c-w)H-\nu-\sigma\le wH,\quad
 H\le(1+O(Q/a))Qm,\quad s_Z=\dim(Z\cap K_i)=E-H-w.       \tag{1}
\]
The \(H\) bound follows also by comparing the common baseline \(s(r+H)\) to its upper. For \(p<c\) we additionally have \(s=d-u_c+j,\ u_c=H-m< C_w(Q-1)m,\ C_w=c/(c-w)\). In bounded \(Q\) we always have \(p<c\).

Choose a large fixed \(C\). For \(m\le Ca\) use the actual small-plane compression of G66 and LINEAR_Q, selecting \(a\) labels with \(H+50m\) total directions in their \(B_i\), distributed equally up to one. This is feasible: \(H+50m\le a(m+j)\), local dimensions are \(O_C(Q+1)\ll b-a\), and \(50m\,s_Z> H w\), since \(H=O(Qm)\), \(E-H-w\ge(Q-1)L-H=(1-o(1))(Q-1)L\), and \(Q/(Q-1)\le21\). The same actual independence modulo selected radials follows from local plane genericity. Keep a projected basis plus \(50m\) vectors; that scalar nullity makes a genuine relation with coefficients in \(Z\cap K_i\). Moving radial correction, including at full support, gives a nonzero outside symmetric tuple in the actual own kernels of span dimension \(e\le50m\). The pinned sequential incidence with \(R_0=r-a\) has left side \((1/2-o(1))a^2b\), since \(q_{\rm old}\le e+a=O_C(a)\) and the ordinary rank floor is \(a-O(Q)\) by rank-locus dimension on the \(R_0\) generic radials. Its right side is \(O_C(a^3)\) since \(N-R_0=E+a=O(a^2)\). This is impossible as \(b/a\to\infty\). Thus \(m>Ca\).

## 2. Ratio and large contacts

The actual pure-arm interpolation used here is unrestricted in the fractional numerator. Put \(v=E/B\), \(v_0=E/b\), \(q=\lfloor v_0\rfloor\ge1,\ e=\lfloor b/(q+1)\rfloor,\ t=\lfloor e v_0\rfloor\). The unrestricted-code pencil (PURE_SECOND.md) applies since \(t\le b<r,\ tb\le eE,\ a\ge q+7\); when \(t=qe\) use the integer-block case there. It supplies \(H\ge v'(m-n_1)\) for \(v'=t/e\), with
\[
 0\le v-v'\le E/(bB)+1/e=O(Q/b),\qquad c(v-v')/a^2=O(a^{-1}).       \tag{2}
\]
We use the actual contact shape, not independent auxiliary Gram spaces.

If \(n_1\ge\gamma a\) for a small fixed \(\gamma>0\), apply the genuine G66 first-side aggregate frame of \(s_0=\min(s,\lfloor A/3\rfloor,\lfloor B/(2A)\rfloor)\). Its first-jet bound \(.95s_0 n_1\) follows as before: every own nonzero matrix has rank \(a-O(Q)\) by the generic rank-locus codimension, the actual injective \(s_0\)-frame evaluation holds by the same rank-witness incidence, and \(2d/(n_1B)+2A/(s_0B)=o(1)\). For \(p<c\), \(s>(Q-1)(1-O(Q/a))w\) gives \(s_0\gg (a/Q) w/L\), and at \(p=c\), \(s=c-w\gg a\) does as well. Degree eight yields excess \(\gg s_0 n_1r\), greater than \(wH\) by a growing factor of order at least \(a/Q\) after cancelling \(w\) and using \(m\le L\). Hence \(n_1<\gamma a\).

We construct an old evaluating frame \(e_0\) for the affine-fiber lemma. In the high but still \(Q\le200\sqrt a\) range \(Q\ge Q_1\) (large fixed \(Q_1\)), \(s\gg Qa\) at \(p<c\), as proved in G66 using \(s>(Q-1)(1-O(Q/a))w+Qj\) and \(j\ge2k_0-2w,\ k_0=a-O(Q)\); at \(p=c\), \(s=c-w\gg a\). Thus a generic frame of \(e_0=\lfloor(1-\lambda)a\rfloor\) forms evaluates injectively at each outside old first mark, by G66 rank-witness incidence \(e_0 AB< k_0(r-1)\), for fixed \(\lambda>0\) and large \(a\).

For bounded \(1.05\le Q<Q_1\), \(p<c\). Write \(x=m/b,\ \tau=d/a^2\). The exact movement comparison in G62 with actual \(w\le L-m\), together with (2), gives
\[
 (b/a)n_1/m\ge1-\tau(1-x)-o(1).
\]
For \(x>.01\) the left side is \(<100\gamma\), so for small \(\gamma\) this bounds \(x\le1-\eta\) with some fixed \(\eta>0\), as \(\tau\le K_*+o(1)\). For \(x\le.01\) this bound is automatic. Then \(s=d-u_c+j\ge (Q-1)(L-C_wm)\gg b\). Let \(t_0=\lceil d/(B-1)\rceil=O_{Q_1}(1)\) and select that many actual outside first marks in the own \(A\times B\) quotient. Any form in \(K_i\) killing those first marks belongs to an \((A-t_0)\times B\) quotient; the other \(r-1-t_0\) generic radial cuts kill it since the possible remaining dimension is \(d-t_0(B-1)\le0\). Thus combined first evaluation is injective on \(K_i\), in particular on \(P_i\). By label symmetry the generic individual evaluation ranks on \(P_i\) are all at least \(s/t_0\). A general \(e_0=\lfloor s/t_0\rfloor\gg b\) plane in \(P_i\) evaluates injectively at all old marks. This uses actual projections and no genericity of an abstract shared quotient.

In either range the affine fiber of varying \(y_i\) at fixed \(T,x_i,z_i\) has dimension \(M\ge m-2a\). The rank bounds (2), (3) of AFFINE_FIBER.md apply. Indeed \(d=O(a^2)\), \(M-t\ge(C-3)a\) for all considered ranks \(t\le a\); in the high range \(e_0\asymp a\), \(b/a^2\le K_*/Q_1\), in the bounded range \(e_0\gg b\). Consequently the matrix kernel ranks there divided by \(a\) are at most \(O(1/C+1/Q_1)+o(1)\), the largest single fiber jet rank divided by \(a\) is at least \(1-\theta'\) for any prescribed \(\theta'>0\) after choosing \(C,Q_1\) large, and the lemma yields
\[
                 \dim\mathcal M-s(r+H)\ge (1-\theta)ar
\]
for any prescribed small \(\theta>0\) and then sufficiently large \(a\). This is a genuine increase modulo the constant affine frame baseline, not a separate projection-space upper estimate counted twice.

## 3. Exact upper contradiction

From \(H\ge v'(m-n_1)\) and (1),
\[
 \dim\mathcal M-s(r+H)\le(r-cv'+wv')m+(c-w)v'n_1.
\]
In units \(a^2b\), \(r-cv=-a^2+O(Qa)\) by \(rL-cE=\sigma\), \(r=(1-O(Q/a))ab\); \(c(v-v')/a^2=O(1/a)\) by (2). Also \(wv'/a^2\le\kappa(1-x)+O(Q/a)\) by \(w\le L-m\); \((c-w)v' n_1/(a^2 b)=O(\gamma)\). Therefore the upper excess divided by \(a^2b\) satisfies
\[
       x[\kappa(1-x)-1]+O(\gamma)+o(1)
       \le\frac{[\kappa-1]_+^2}{4\kappa}+O(\gamma)+o(1).
\]
The model maximum is strictly below 1 for \(\kappa\le3+2\sqrt2-\varepsilon\), uniformly by the compact coefficient range. Choose \(\gamma,\theta\) small compared with that gap, and then \(C,Q_1\) and \(a\) large. This contradicts the lower excess. It proves full actual ordinary tangent rank in the stated band, with the bounded grid from the literal \(abc\)-minor of degree at most \(2abc\). Neither a rank-locus restriction on Gale supports nor a parity or critical slack restriction was used.
