# Higher deficit: a uniform high-aspect cutoff with coefficient one asymptotically

**M.** In strict rectangular H3 write \(X=b/a,\ Q=E/L\).
Fix \(0<\epsilon\le1/2\) and \(C=\lceil1000/\epsilon\rceil\).
If
\[
 X\ge10^6 C^2,\qquad Q\ge2,\qquad Qb\le(1-\epsilon)a^2 ,
\]
then the actual critical tangent sum is onto and H3 has an integer
witness. The last inequality follows from \(ac\ge b^2/(1-\epsilon)\),
because \(Q\le ab/c\). There is no upper bound on \(Q,X\), or on the
Gale ranks or slack. The large absolute threshold on \(X\) is not optimized.
## Bounds for both contact projections

Use the contact notation \(A=a-1,B=b-1,N=ab,Y=Q-1,d=E-L\)
and \(p,w,j,m,H,n_1,n_2\) of earlier plane and mixed tests.
In this regime \(Q/a\le1/X,\ a\ge2X,\ L/b\le1+1/X\).
Put \(x_0=(E+1)/N\le(Q/a)(1+2/X)\le(1+2/X)/X\).
The floor formula for \(E\) gives \(c/L>1/x_0-1>X-3\), and
\[
 C_*-1=\frac{L}{c-L}<\frac{x_0}{1-2x_0}
        \le (Q/a)(1+6/X),\qquad C_*=\frac{c}{c-L}.
\]
In particular \(c>2L\). The case \(p=c,s=1\) is excluded by
CONTACT_REFINEMENTS, so the applicable denominator dimension in
the mixed test is always the actual \(H=\dim\sum J_i\).
The general movement estimate \(H\le rm/(c-L)\), with
\(r=cQ+\sigma/L,\ 0\le\sigma<L+c\) gives
\[
 \frac{H}{Qm}\le 1+\frac Qa(1+6/X)+\frac{2}{QL}<1.01 .
\]
Here \((1+c/L)/(c-L)\le 2/L\) since \(c\ge3L\).
If \(Q<4/\epsilon\) then \(c>E\) since \(c/L>X-3>Q\);
thus \(p<c\) and in this subcase sharpen movement to
\[
 H-m<C_*Ym,\qquad H/(Qm)<1+(Q-1)(1+6/X)/a .
\]
Indeed \((c-w)(H-m)\le(r-c)m-\nu-\sigma<cYm\), and \(m\le L\).

Set \(v=E/B\le Q(1+2/X)\), \(e_0=\lfloor a/v\rfloor\),
\(t_0=\lfloor e_0v\rfloor\ge a(1-2/X)\).
The fractional pure-arm inequality and
\(e_0/t_0\le(1+1/t_0)/v\) give
\[
   m-n_1\le(B/L)(1+1/t_0)\frac{H}{Qm}\,m .
\]
Here \(1/t_0\le(1+3/X)/a\), and \(2/(QL)\le1/(aX)\).
For \(Q<4/\epsilon\) the product of these last two factors
\((1+1/t_0)H/(Qm)\) is at most \(1+Q(1+10/X)/a\);
for \(Q\ge4/\epsilon\) it is at most \(1+(Q+1+12Q/X)/a\).
Both are at most \(1+(1+\epsilon/3)Q/a\) (expand, using
\(a\ge2X,\ Q\ge2,\ X\ge10^6C^2\)).
So
\[
 n_1\ge\frac{a-1-(1+\epsilon/3)Qb/a}{L}m
       \ge .6\,\epsilon a m/L .
\]
Transposing interpolation (with rounding loss at most \(2/b\)
and \(E/A<b\)) gives \(m-n_2\le(1.01/(1-2/b))(A/L)m<.01m\).
Also \(m\ge1,\ w>0,\ m<L\). The exact loss estimate of
MIXED_HESSIAN gives \(d-H+m+j\ge (1-2L/c)Y(L-m)>.98Y(L-m)\);
it applies for both values of the support branch here.

## The necessary auxiliary differential is onto

In each plane or mixed rectangle test use the symmetric generic
witnesses of SYMMETRIC_SUBMERSION. We claim the old coefficient
differential is onto for all integer \(1\le e\le Ca\) (at most
\(a\) selected labels for the plane). Let \((a',b',R_0)\) be the
old dimensions and count: either \((a,b,r-t)\) or
\((a-1,b-1,r-1)\). The generic old pairs have
\(R_0> .99N,\ a'b'-R_0+a'<1.02Qb\), by \(Q/a\le1/X\) and \(L/b\le1+1/X\).
A nonzero annihilator would yield a symmetric list of nonzero forms
\(G_i\) on these pairs, all vanishing on all old radials, and each
separately singular at its own pair. Its image dimension is
\(e'\le e\), just as in SYMMETRIC_SUBMERSION; no assertion is made
about arbitrary nongeneric lists. Every \(G_i\) has rank \(k'>.9a\)
since \(.9a(b+.1a)<.99N\). Use the sequential estimate of LONG_RADIAL:
\[
 M_0(b'-2q_*)\le(a'b'-R_0+a')q_*+a'f(e'-f),\qquad
 M_0=\sum_{\ell=1}^{a'}\min(\ell-1,k'),\quad q_*=f+z .
\]
Here \(M_0>.4a^2\), from just the terms through
\(\lfloor .9a\rfloor\); \(q_*\le(C+1)a\) gives \(b'-2q_*>.99b\).
Dividing by \(a^2b\) gives a contradiction:
\[
 .396 < \frac{1.02(C+1)+C^2/4}{X} < .396 .
\]
Here the square term is bounded using \(b/a=X\). This proves the claimed generic differential.

## Large contacts

For \(m\ge10a/\epsilon\) use the integer rectangle sizes
\[
 x=\lceil\epsilon a m/(3L)\rceil,\quad
 y=\lceil 6 QL/(\epsilon a)\rceil,\quad e=\lceil20a/\epsilon\rceil .
\]
These satisfy \(x\le n_1,\ x+y<7a/\epsilon<.99m\le n_2\).
Indeed \(QL/a\le (1-\epsilon)a+Q\le a\), and \(x\le\epsilon a/3+1\).
Moreover \(xy\ge2Qm\) and \(xy-H+m+j>(.99Q+1)m\ge e\).
Apply (M) using the generic auxiliary differential just proved.
It gives \(e(.98Y)(L-m)\le(x+y)(L-m)\), impossible.

## Small contacts

Otherwise \(m<10a/\epsilon\). Now
\[
 (Q-1)L-H>E/3
\]
since \(H<1.01Q(10a/\epsilon)\), \(Q\ge2\) and \(L\ge b=Xa\).
Write \(\alpha=100/\epsilon,\ M_{\min}=\lceil8\alpha\rceil\).
If \(m\le M_{\min}\), choose one direction per label with
\(t=H+\lceil a/2\rceil\), \(e=t-H\). Then \(t+1\le a\),
\(e\le Ca\), and the plane test (3) would imply
\(aE/6<e(E-H-L+1)\le H(L-1)<1.01mE\), impossible.
If \(m>M_{\min}\), take
\[
 M=\min(m,M_{\min}+\lceil10Qm/a\rceil),\qquad
 t=\lceil(H+\alpha a)/M\rceil,\qquad e=tM-H .
\]
Here \(M/a\le(M_{\min}+1)/a+100/(\epsilon X)<.01\) and
\(\alpha a/M\le a/8\).
If \(M=m\) then \(H/M<1.01Q\le1.01a/X\); otherwise \(H/M<.101a\).
Hence \(t+M\le a\) and \(\alpha a\le e<\alpha a+M\le Ca\).
The plane test with these genuine contact subplanes yields
\[
 \alpha a E/3< e(E-H-L+M)\le H(L-M)<1.01mE<10.1 a E/\epsilon,
\]
again impossible. In the plane estimate its factor \(E-H-L+M\)
uses the chosen \(M\), not \(m+j\); it exceeds \(E/3\) by the same
bound \((Q-1)L-H>E/3\). Thus the conclusion holds regardless of
the contact size.

A full minor of the actual tangent matrix has total degree at most
\(2abc\). Interpolation in each coordinate on \(\{0,\ldots,2abc\}\)
gives the integer witness. This replaces a numerical cutoff in
a stated aspect range, not the complete negative-layer classification.

## All eligible third dimensions at very high aspect

For fixed \(0<\epsilon\le1/10\), assume the same \(X\) threshold
and \(a\ge(1+10\epsilon)X^2\). Then every permitted \(c\) satisfies
H3. Indeed \(E<2L\) is already covered by QUADRATIC_TAIL
(or the equality case), since \(25Qb<50b\le a^2\).
For \(E\ge2L,\ c\ge Xb/(1-\epsilon)\) use the theorem just
proved. Otherwise \(L+c<(1+2\epsilon)aX^2\) and set
\(T_0=a/[(1+2\epsilon)X]\). The floor formula gives
\(E\ge\lfloor T_0\rfloor L\); the canonical index is at least
\(\lfloor T_0\rfloor\) since \(f(t)\le tL\) and
\(T_0\le a/(X)\ll a\).
Known equality and positive cases need no new proof. For a strict
negative case the existing WIDE_FREE criterion holds because
\[
 (t-22)t(t-1)>(T_0-23)(T_0-1)(T_0-2)
 \ge(1-\epsilon)T_0^3
 \ge\frac{(1-\epsilon)(1+10\epsilon)^2}{(1+2\epsilon)^3}aX > L .
\]
Use \(T_0\ge26/\epsilon\), \(\epsilon\le1/10\).
The coefficient in the last expression exceeds \(1+\epsilon\)
by expansion, while \(L/(aX)\le1+1/X<1+\epsilon\).
Equivalently, for every fixed \(\delta>0\), sufficiently large
\(X\) and \(a\ge(1+\delta)X^2\) suffice for all admissible \(c\).
This does not prove all aspect ratios or all smaller \(a\).
