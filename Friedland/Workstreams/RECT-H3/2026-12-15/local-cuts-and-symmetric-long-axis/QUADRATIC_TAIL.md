# Completing the lower part of the same interval

Under \(a\ge1000,\ b\ge4a,\ 25Qb\le a^2\), the conclusion of the preceding small-deficit corollary also holds for **every** \(1<Q<3/2\). Thus under these gates one obtains all \(L<E<2L\), with no lower bound on \(E-L\). This part uses the long-selection and sequential old-space estimate (3) of linear-50-and-global-negative-packets/LONG_RADIAL.md at f365461f461b6ee9371d49c8a32fa70b0e8183e0, not its numerical application.

Put \(X=b/a\), \(Y=Q-1\). The estimates \(c>E,\ w/(c-w)<1.5Q/a\) of the quadratic contact note still hold: in the check of \(c>E\) replace \(Q+1\le5Q/3\) by \(Q+1\le2Q\). Thus \(p<c,\ H=E-p\) and with \(u'=H-m\) we have
\[
 0\le j+\Delta\le u'<1.003Ym,\qquad
 H\le1.003 Qm,\qquad s=d-u'+j,\qquad d=E-L .
\]
As before the pure-second bound gives first projection rank
\[
   n_1(J_i)\ge m\left[\frac{a-1}{L}-3.51Q/a\right]>.658\,am/b ;
\]
here use \(H\le Q(1+1.5Q/a)m\) and \((1.5+2/Q)/(1-2/a)<3.51\). In this interval \(a-1-k<(5/3)(Q-1)<1\), so \(k=a-1\) and \(\delta\ge n_1(J_i)\).

**Large contact.** If \(4\le X\le8\) and \(m\ge .12\sqrt N\), then \(\delta>.658(.12)a/\sqrt8>.027a\), so shadow degree 9 suffices: \((.027a)^9/9!>8a^2\) for \(a\ge1000\). If \(X>8\) and \(m\ge .18\sqrt N\), then \(\delta>.658(.18)5\sqrt a>.59\sqrt a\). Degree 12 suffices since
\[
 \binom{\delta+12}{12}>\prod_{i=1}^{12}(.59\sqrt a+i)/12!>a^3/25\ge N .
\]
Indeed at \(a=1000\) the product exceeds \(\binom{30}{12}=86493225>40000000\); its ratio to \(a^3\) is increasing by logarithmic differentiation as \(.59\sqrt a>12\). Thus in the first case
\[
 .658\cdot25 Q/a <\delta/m\le 10LH/(nm)<12.58Q/a
\]
and in the second \(\delta/m\le13LH/(nm)<14.72Q/a\) using \(L\le1.125 b\). Both contradict the lower bound. Here \(n=N-p>.9975N\).

**Small contact.** We therefore have \(m<.12\sqrt N\) if \(4\le X\le8\), and \(m<.18\sqrt N\) otherwise. In both ranges \(m/L<.058\) (use \(L/a=1+X-2/a\)), so \(s>.941d\). Now \(u'=0\) would force \(j=0,\ s=d\), contradicting the common tangent theorem since \(r>5L+11\). For \(u'\ge1\) take the global lines \(V\cap J_i\) of EXACT_RADIAL_KERNEL.md, where \(V\subset S\) is general of dimension \(u'+1\). The original fixed-contact argument applies since \(p<c\); equivalently use the derivative (2) of the relation-rank note with \(J_i\subset B_i\). At
\[
       t=\lfloor (u'+1)p/s\rfloor+1 < (2.006\cdot1.5/.941)m+1
\]
the kernel of \(\bigoplus_{i\le t}P_i\to P\otimes V\) is nonzero by dimension. Thus \(t<.39\sqrt N\) for \(X\le8\) and \(t<.582\sqrt N\) otherwise. In particular \(2t<b,\ r-t\ge b\) and \(n_1(J_i)>0\); selected lift independence follows from the long-selection argument. The old coefficients of a general kernel element consequently give an old covering space of dimension \(1\le e\le t\), with every old label represented by a nonzero separately singular form and with old-label permutation symmetry. This is exactly the setup of the sequential old-space estimate. No smaller support bound from a nonsymmetric cut is needed.

For clarity, write \(R=r-t\), let \(k'\) be the common rank of the old forms and use \(f_0,z_0,q_0=f_0+z_0\) of that estimate (not the budget polynomial). Its conclusion is
\[
 M_0(b-2q_0)\le(E+t)f_0+(E+t+a)z_0+a f_0(e-f_0),
 \quad M_0=\sum_{i=1}^a\min(i-1,k'),\qquad q_0\le e+a.
\]
We need only \(k'>.98a\), which follows from the generic old-rank bound: \(E+t<2.2 b\), whereas \((a-k')(b-k')\ge.015N>2.2b\) if \(k'\le.98a\). Thus \(M_0>.49a^2\) by summing the progression (loss from \(a(a-1)/2\) at most \(.02a(.02a+1)/2\)). For \(X\le8\), \(q_0<.445b\); the left side exceeds \(.0539a^2b\). Dividing the right side by \(a^2b\) gives at most
\[
        (1.875+.195+.25)(.445)(.008)+.39^2/4<.047 .
\]
For \(X>8\), \(q_0<.331b\); the left side exceeds \(.165 a^2b\), while the normalized right side is less than
\[
         2.45(.331)/25+.582^2/4<.118 .
\]
Both are impossible. The use of the sequential estimate respects genericity among the old labels and does not suppose independence of old coefficients and old pairs. The full tangent minor and integer-grid conclusion follow as before.
