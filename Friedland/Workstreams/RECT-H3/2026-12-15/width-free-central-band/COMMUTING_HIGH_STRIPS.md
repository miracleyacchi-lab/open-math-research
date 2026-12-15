# Commuting Fourier model at the new strips \(d=kb\)

**M.** In strict rectangular H3 suppose \(k\ge1,\ a\ge2k+3,\ d=kb\). Put \(s=k+1,\ A=a-2,\ X=a-k-1,\ \alpha=kA,\ E=sb+A\). A literal \((n-u)\)-row Gale block on \(n=su-e\le b\) selected labels is injective under
\[
                       \alpha u\ge Le,\qquad
                       e=0\ \text{or}\ k\le e<u .
\]
As consequences, all admissible \(c\) are covered when \(b\ge10a^4\), and the perfect family below with \(b/a^2\to1\) and \(k\) unbounded is covered exactly. These are the strips \(\eta=-k\), one beyond the former allowed signed-offset range \(1-k\le\eta\le a-2k-3\).

Use the actual normalized Fourier core of
`exact-fourier-incidence-and-quadratic-rounding/MODEL.md` at main f96d030f108cd0b7af29f4328f4be52afa4f2b0a, but here \(G=a-k-3\) ordinary extra rows and no mixed rows. Choose the \(b\) distinguished second factors \(y_i\) as basis vectors and their first marks \((0,t_i^u,\ldots,t_i^{(k+1)u},1,0,\ldots)\). The first-row \(R\) lies in the space of \(k+1\) group indicators by \(b-k-1\) actual annihilator pairs; the first \(k\) groups own \(u\) labels each and the last owns \(u-e\). The only remaining polynomial \(R_B\) has \(e\) parameters. For every extra row \(l\) use exactly the actual commuting eigenpairs of the \(d=b\) paper, now \(e_l+\phi e_0+\theta e_{k+1}\), using common eigenbasis of \(N_l,M_l\) on \(\ker\beta\). Then
\[
 H_l=-R N_l-Q_{k+1}M_l+c_l\beta,\qquad
 c_l(t_i)=R_B(t_i)(\beta_BN_l)(y_i)+Q_{k+1}(t_i)(M_l y_i).
\]
The free choice of \(\beta_BN_l\) for fixed generic \(M_l\) is identical to \(d=b\), as \(\beta_B\) is nonzero on a general eigenbasis of \(\ker\beta\). The literal radial-pair count is \(b+(b-k-1)+G(b-1)=r\), yielding \(E=sb+A\) actual unused coordinates.

The unchanged core factorization gives \(b\) polynomials \(S_j\) of degree \(<e\), with \(Q_{k+1,j}\) their injective top-\(u\)-block images under multiplication by \(p_n\). The normalized own-column cuts have rank \(k\) for each of the \(n\) owned columns when \(e\ge k\), by the same polynomial low-coefficient and tail minors of MODEL. This calculation uses only the distinguished-factor core and not its formerly positive number of mixed rows, so applies here. It gives \(be-kn+e\) unknown parameters including \(R_B\). If \(e=0\), Q and \(R_B\) are zero directly.

For any nonzero tuple, \(Q_{k+1}\) and \(R_B\) simultaneously vanish on at most \(u-1\) nodes by polynomial degree and the injective core parameterization. At every other selected node each graph row's output is a freely variable scalar, by varying its independent indicator-functional \(\beta_BN_l\) or \(M_l y_i\in\ker\beta\); in the latter case the own coordinate of \(Q_{k+1}(t_i)\) is zero, excluding a nonzero multiple of \(\beta\). Outside the common zeros, these equations have independent output coordinates. Their rank modulo the degree-\(<u\) evaluation code for \(c_l\) is exactly \(n-u\), by elementary Vandermonde extension at at most \(u-1\) zero nodes. Thus the same incidence argument as in the one-strip proof applies without mixed-row penalties: its projective candidate dimension is \(be-kn+e-1< G(n-u)\) since
\[
 G(n-u)-(be-kn+e)=\alpha u-Le\ge0.
\]
Generic actual graph parameters leave no nonzero candidate.

## All \(c\) at large width

Set \(T=sc-r\), \(\sigma=\alpha c-LT\). If \(T\le0\), zero-excess blocks and underfilling suffice. Otherwise \(T<s^{-1}\alpha X\) and \(T+1>(r-1)(\alpha-1)/(E+1)>k\): these follow from the two critical inequalities, \(r-1\ge(X-1)b\ge(k+1)b\), \(E+1\le(k+2)b\), and \(\alpha\ge k(2k+1)\). Put \(p=\lceil\alpha/s\rceil-1\ge2k-1\), \(p\ge\alpha/(2s)\). Therefore split \(T\) into \(J=\lceil T/p\rceil\le2a\) integers \(k\le e_i\le p\) (if \(J\ge2,\ (J-1)p\ge Jk-1\)). Taking \(u_i=\lceil Le_i/\alpha\rceil\) gives \(n_i= s u_i-e_i<Ee_i/\alpha+s <b\) at \(b\ge10a^4\), using \(Ee_i/\alpha\le b-b/\alpha+A/s\). The values satisfy \(u_i>e_i\). Exact division gives
\[
  rL/E= Xb/s+A\{X(s-1)-s\}/s^2
           - A^2 a(s-1)/(s^2 E).
\]
At this width the last positive correction is below \(1/s^2\), so any integral \(c\le rL/E\) is below the earlier lattice value by at least \(1/s^2\). Hence
\[
 \sigma\ge [E-A^2 a(s-1)]/s^2>2a\alpha .
\]
This covers all ceiling losses, \(\sum_i u_i\le c\). Fill by \(e=0,u=1\) blocks to give exactly \(r\) labels and \(c\) third directions. Intersect the local actual rank opens and use the ordinary Gale and grid bridge.

## Perfect family at the square-width scale

For integers \(k\ge2,\ t\ge3\), put
\[
    s=k+1,\quad a=ts-1,\quad A=a-2,\quad b=A(tk-1),\quad
    c=t A\big[k(t-1)-1\big].
\]
Then \(L=t k A\), \(d=kb\), \(E=akA\), \(r=a A[k(t-1)-1]\), and \(\sigma=0\); these follow by substitution and the exact critical rank formula. Strict admissibility holds: \(a\le b\), \(c>b\) since \(t k(t-2)-t+1>0\), and \(c<r<(a-1)(b-1)\). The excess \(T=A[k(t-1)-1]\) is at least \(k\). Put \(p=\lfloor b/a\rfloor\ge tk-3\ge2k-1\) and split \(T\) into integers in \([k,p]\) as above. With \(u_i=t e_i,\ n_i=(st-1)e_i=a e_i\), the local exact budget holds and \(n_i\le b\). These \(u_i\)'s sum exactly to \(c\). For fixed \(t\), \(b/a^2\to1\) as \(k\to\infty\). This family is outside the previous signed \(d=k(b-1)-\eta,\ \eta\ge1-k\) model at its indicated \(k\), not a claim of exhaustively new formats versus all archived techniques.

All stated conclusions are true critical tangent rank followed by a nonzero ordinary maximal minor (degree at most \(2abc\)) and the prescribed integer grid. Unrestricted H3 and general offsets beyond \(d=kb\) remain open.
