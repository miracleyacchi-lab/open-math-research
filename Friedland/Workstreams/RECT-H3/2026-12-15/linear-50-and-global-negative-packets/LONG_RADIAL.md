# Long selections in the radial kernel and a linear aspect criterion

**Theorem.** In strict H3, if \(a\ge1000,\ ac\ge200b^2\), the ordinary tangent sum is surjective and gives the integer-grid conclusion. The case \(E\ge2L\) is the mixed Hessian rectangle theorem. Here we prove \(E<2L\). No upper bound on any Gale rank or requirement \(k<a-1\) occurs.

Use the inputs and notation of the mixed Hessian rectangle theorem, including \(Q=E/L,\ X=b/a,\ H=\dim\sum J_i,\ n_1=\dim\pi_1J_i\). Also use the exact radial kernel (8) and correction (9) of bounded-gale-closure-and-extended-negative-routing/EXACT_RADIAL_KERNEL.md at 87ed16838845c370305013c0afba42c1686cc25d, only in the case \(p<c\) proved there.

Suppose a generic defect. The \(d=E-L=0\) case is immediate from \(K_i=0\), so assume \(0<Y=d/L<1\). Now \(p\le E<2L<c\), \(H=E-p,\ a>200X,\ r>.99N\). Put \(u=H-m\). The sharper movement calculation gives
\[
         j+\Delta\le u<\frac{cYm}{c-w}\le 1.02Ym,\qquad
         \Delta=(a-1-k)(b-1-k),\qquad s=d-u+j.             \tag{1}
\]
Indeed \((c-w)u+\nu+\sigma\le(r-c)m\), where \(r-c=cY+\sigma/L\). Thus \(H\le(1+.011/X)Qm\) using \(L/c\le .01/X\). Fractional pure-arm interpolation gives \(n_1>.47m/X\): the pure second part is at most \((1+.011/X)(b-1)m/[(1-2/a)L]\le(1+.023/X)(b-1)m/L\), and \((a-1)/L\ge.499/X\).

## Contact size

We claim
\[
 m<.15a\quad (X\le8),\qquad
 m<\sqrt N/9\quad (X>8).                                 \tag{2}
\]
Otherwise, write \(\delta=\rho-s\). The \(m-\delta\) dimensional intersection \(B_i\cap\ker H_{F_i}\subset J_i\) has first projection of dimension at most \(a-1-k\), so
\(\delta\ge n_1-(a-1-k)\). When \(X\ge1.1\), (1) implies \(a-1-k\le\Delta/(b-a)<.051m/X\). When \(X<1.1\), we have \(m\ge.15a\ge150\), so \(a-1-k\le\sqrt{1.02m}<.10m/X\). In particular
\[
                     \delta>.36m/X.
\]
Let \(Z=a/X>200\). For \(X\le8\), \(\delta>.054 Z\) implies \(\binom{\delta+20}{20}\ge N=Z^2X^3\). Indeed at \(Z=200\), even \(\binom{30}{20}=30045015>200^2\cdot8^3\), and \(\prod_{j=1}^{20}(.054 Z+j)/Z^2\) increases for \(Z\ge200\) by logarithmic differentiation (the first four terms alone contribute more than \(2/Z\)). For \(X>8\), \(\delta>.04Z\sqrt X\), and \((.04Z\sqrt X)^{20}/20!>Z^2X^3\) follows by monotonicity of their ratio and \(22^{20}/20!>200^2\cdot 8^3\).

The normalized shadow estimate of CONTACT_PLANES.md at degree 20 now gives
\[
       .36/X < \delta/m\le \frac{21 LH}{rm}
       <\frac{21\cdot2.026(1+X)}{.99Xa},
\]
impossible since \((1+X)/a<.006\). This proves (2).

## Compressing a relation beyond the short-label range

If \(u=0\), then \(j=0,\ s=d\), giving a nonzero common projected tangent, excluded by diagonal-threshold-and-larger-defect-free-band/COMMON_TANGENT.md since \(r>5L+11\). Otherwise \(u\ge1\). By (2), \(m/L<.076\), hence \(s>.922d\). Set
\[
                   t=\lfloor (u+1)p/s\rfloor+1 .
\]
Equation (1), \(p<E<2L\) and \(u+1\le2u\) give \(t<4.43m+1\). Thus \(t<.67a\) for \(X\le8\), and \(t<.52\sqrt N\) for \(X>8\).

Take a general \((u+1)\)-plane \(V\subset\sum J_i\). As in EXACT_RADIAL_KERNEL.md take the lines \(\beta_i=V\cap J_i\), and their lifts \(D_i\) to actual pair tangents. All these lines have nonzero first velocity: for fixed \(i\) the line is general in \(J_i\) by the generic Grassmann choice and \(n_1>0\); intersect finitely many open conditions. In order to apply the radial argument we need the selected \(D_i\) to be independent modulo the selected radials.

For \(X\le8\) the short selection proof in EXACT_RADIAL_KERNEL.md applies since \(t<a\), and the auxiliary submersion there holds: \(r-t>.989N,\ r-2t+1>.988N\), and \(K>.8a\), sufficient for (10) at \(t<.67a\). This contradicts \(ts>(u+1)p\). Hence consider \(X>8\).

Write \(L_i'=\langle R_i,D_i\rangle\), a two-plane. By generic permutation symmetry the dimension \(f(j)\) of any sum of \(j\) such spaces depends only on \(j\). Its successive increments are nonincreasing by submodularity. If \(f(t)<2t\), the next increment is at most one and is positive since \(f(r)\ge r>2t\). Consequently each outside \(L_i'\) meets the sum over a fixed \(t\)-set in a line. None of the lines can be the radial line: otherwise all are by symmetry and the \(r-t>2t\) independent outside radials could not fit. But each nonradial tangent representative has the second mark \(y_i\) in its row space, by contraction with a functional killing \(x_i\) and not the first velocity. The fixed sum has joint row support of dimension at most \(2t\), since each two-plane uses only its second mark and one second velocity. This cannot contain every outside \(y_i\), as \(2t<b,\ r-t\ge b\). This proves the required independence for long selections.

Because \(ts>(u+1)p\), choose a general nonzero kernel element of
\(\bigoplus_{i\le t}P_i\to P\otimes V,\ (G_i)\mapsto\sum G_i\otimes\beta_i\).
By (8)–(9) of EXACT_RADIAL_KERNEL.md, in the unique expansion
\[
                \sum_{i\le t}G_i\otimes D_i
                  =\sum_{j=1}^r G'_j\otimes R_j
\]
every old \(G'_j\), \(j>t\), belongs to \(P_j\). By independence just proved, some old coefficient is nonzero. Their span has dimension \(1\le e\le t\) since they lie in the span of the selected \(G_i\). The tuple is generically symmetric on the old labels by the irreducible choices on constant-rank opens. In particular the old coefficients are all nonzero. The next argument uses this symmetry, not an assertion about arbitrary full-spark tuples.

## Sequential incidence of the old coefficient space

Let \(R=r-t\) and write the old coefficients in a basis \(F:\mathbb C^e\hookrightarrow (A_{\rm amb}\otimes B_{\rm amb})^*\) of their span, as \(G'_i=F(v_i)\). Here the ambient dimensions are \(a,b\). Every form in the image vanishes radially at each old pair, and \(G'_i\) separately kills its own pair. Define
\[
 C(x):v\longmapsto F(v)^t x,\quad
 W_i=\operatorname{im}C(x_i),\quad Q_i=W_i+\operatorname{row}(G'_i),
 \quad f=\dim W_i,\quad q=f+z=\dim Q_i,\quad k'=\operatorname{rank}G'_i.
\]
All these dimensions are uniform at the old labels. Since the old pairs are generic and \(R>.98N\), the usual rank-stratum incidence gives \(k'>.8a\). We claim, with \(M=\sum_{j=1}^a\min(j-1,k')\),
\[
             M(b-2q)\le(N-R)f+(N-R+a)z+a f(e-f).           \tag{3}
\]

Relabel the first \(a\) old first vectors as a basis. After choosing these first vectors freely, choose their spaces \(Q_j\) sequentially. At step \(j\), \(Q_j\) contains \(\min(j-1,k')\) independent vectors from the corresponding earlier \(Q_i\), namely \((G'_j)^t x_i\in W_i\cap Q_j\). Indeed the other old first vectors span the first axis, so some \(k'\) images are independent and every such choice is by symmetry fixing \(j\). With \(m_j=\min(j-1,k')\), charge \(m_j q\) parameters for those vectors in the preceding spaces and \((q-m_j)(b-q)\) for the new space through them. This costs \(q(b-q)-m_j(b-2q)\). Charge \(fz\) more for each \(W_j\subset Q_j\) and \(ef\) for each map \(C(x_j)\) into \(W_j\). These maps determine all of \(F\). No parameters for marking the \(v_i\) are required: only existence of witnesses is used, and the count bounds the projected data. No change-of-basis subtraction is needed.

Each further old \(x_i\) costs at least \(z\) conditions: at rank \(f\), the tangent condition for \(C(x)\) on that rank stratum sends the kernel into \(W_i\); applying to \(v_i\) requires \((G'_i)^t\dot x\in W_i\), of codimension \(z\). Each old \(y_i\) is orthogonal to \(W_i\), costing \(f\). These are bounds on local fiber dimension for the fixed map \(F\), and hence bound the whole projected incidence by stratification. Dominance over the old pairs implies
\[
        Rf+(R-a)z\le a[q(b-q)+fz+ef]-M(b-2q).
\]
Expanding the right side and dropping \(-azq\) proves (3).

Finally \(X>8,\ e\le t<.52\sqrt N,\ q\le e+a<.31b,\ M>.45a^2\), and \(N-R+a=E+t+a<2.57b\). The left side of (3) exceeds \(.171a^2b\), whereas its right side is at most
\[
          2.57b\cdot .31b + a e^2/4
             < (.004+.0676)a^2b
\]
because \(b<a^2/200\). This contradiction proves the theorem. The full tangent minor has degree at most \(2abc\), so interpolation in each variable yields the stated integer grid. The proof does not cover \(ac<200b^2\) or assert Lean acceptance.
