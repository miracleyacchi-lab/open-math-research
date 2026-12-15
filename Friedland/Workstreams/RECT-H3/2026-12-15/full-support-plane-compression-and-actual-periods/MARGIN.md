# A margin from coefficient one at linear higher-layer ratio

**M.** For any fixed \(0<\epsilon\le1/2\), in strict rectangular H3 suppose
\[
 a\ge10^8/\epsilon^4,\quad
 2\le Q=E/L\le \epsilon^2 a/50000,\qquad
 a^2/(120Q)\le b\le(1-\epsilon)a^2/Q.
\]
Then the ordinary critical tangent map has full rank and gives the
integer-grid witness. Unlike the previous asymptotic coefficient-one
theorem, the lower ratio bound needed here is only
\(X=b/a\ge50000/(120\epsilon^2)\). No support-rank or slack condition.
This complements the effective fixed-coefficient theorem in
[LINEAR_Q](LINEAR_Q.md), which permits a larger \(Q\) for its fixed coefficient.

## Movement and the first projection

Put \(D=Q-1,\ d=E-L,\ X=b/a,\ A=a-1,\ B=b-1,\ N=ab\).
Keep \(S,H,Z,s_Z\) and the tangent notation of LINEAR_Q. Our assumptions
give \(X\ge1666,\ a\ge2X,\ Q/a\le\epsilon^2/50000\).
As in the previous high-aspect coefficient-one argument, with
\(x_0=(E+1)/N\le(Q/a)(1+2/X)\) the floor formula yields
\(c/L>1/x_0-1>X-3\) and
\(C_*-1=c/(c-L)-1\le(Q/a)(1+6/X)\).
If \(Q<100/\epsilon\) then \(a>2Q(Q+1)\), so \(c/L>Q\),
\(p<c\). In all cases use \(H/(Qm)\le1+(Q/a)(1+6/X)+2/(QL)\),
which is less than \(1.001\). When \(p<c\), the sharper bound is
\(H/(Qm)<1+((Q-1)/a)(1+6/X)\).

Set \(v=E/B\) and use \(t=\lfloor \lfloor a/v\rfloor v\rfloor\) in
fractional interpolation. Here \(v\le Q(1+2/X)\),
\(t\ge a(1-2/X)\), \(1/t\le(1+3/X)/a\).
The two numerical product estimates from HIGHER_LAYERS hold at these
sizes as well, by expansion:
\[
 (1+1/t)\frac{H}{Qm}\le
 \begin{cases}
 1+(1+10/X)Q/a & p<c,\\
 1+(Q+1+12Q/X)/a & p=c .
 \end{cases}
\]
In the latter branch \(Q\ge100/\epsilon\).
Since \(12/X\le.0288\epsilon^2\), both bounds are at most
\(1+(1+.03\epsilon)Q/a\).
The pure-arm inequality therefore gives
\[
 n=\dim\pi_1J_i
 \ \ge\ \frac{a-1-(1+.02\epsilon)Qb/a}{L}m
 \ >\ .9\epsilon a m/L .
\]
We use \(B/L=1-A/L\), \(Qb/a^2\le1-\epsilon\) and \(a\ge10^8/\epsilon^4\).
The subspaces \(B_i\) used for compression coincide with
\(K_i^\perp\cap Z^\perp\) at both support ranks by LINEAR_Q,
since \(p=c\) implies \(s\ge c-L>1\).

## Large contacts

Suppose \(m\ge .36\sqrt N\). Since
\(L/(a\sqrt b)\le(1+1/X)/\sqrt Q\), we have
\(n>.323\epsilon\sqrt{aQ}>70Q\).
The small-frame incidence applies as in LINEAR_Q:
\(d/(AB)<.000003\) so \(R_{\rm old}>.99AB\), the rank gate there
is unchanged, and \(s_0=\min(s,\lfloor A/3\rfloor,\lfloor B/(2A)\rfloor)\).
Consequently its determinant bound gives
\(1-h_0/(s_0n)\le 2d/(nB)+2A/(s_0B)<.05\).
The \(\lceil n/2\rceil\) variables suffice for degree 40, since
\(n/2>.22\epsilon\sqrt a\) and
\((.22\epsilon\sqrt a)^{40}/40!>a^3\ge N\).
The inequality follows at \(a=10^8/\epsilon^4\) from
\(.22^{40}10^{136}\epsilon^{-28}>40!\), and improves thereafter.
Thus the same vector-valued frame shadow and both versions of its
upper bound give \((.45/41)s_0 n r\le wH\).

Here \(s_0>(200/\epsilon) w/L\). For its \(s\) term use
\(s>D w/C_*\) when \(p<c\) and \(s\ge c-L\) when \(p=c\).
For the two other terms use \(w\le L\),
\(\lfloor A/3\rfloor>200/\epsilon\) and
\(\lfloor B/(2A)\rfloor>200/\epsilon\) from
\(X\ge50000/(120\epsilon^2)\).
Also
\[
 \frac{ar}{L^2}
 \ge Q\big[(1+1/X)^{-2}-1/X\big]>.99Q
\]
by \(Qb\le a^2\) and \(E=QL\).
Substituting the lower bound on \(n\) and \(H<1.001Qm\)
would require \(1.001>(.45/41)(200)(.9)(.99)>1.9\).
Thus \(m<.36\sqrt N\).

## Small contacts and actual plane compression

Now \(m/L<.36/\sqrt X<.0089\) and
\(s_Z=d-H+m+j>(Q-1)L-1.001Qm>.982D L\).
For \(e_0=\lfloor .8\sqrt N\rfloor\) both
\((a(m+j)-H)s_Z\) and \(e_0s_Z\) exceed \(Hw\), as
\(a(m+j)-H>.999am,\ e_0>(.799/.36)m,\ Q/D\le2\).
Choose \(a\) labels with \(\min(a(m+j),H+e_0)\) actual
directions as equally as possible, exactly as in LINEAR_Q.
The per-label count is at most \(b-a\) since
\((H+e_0)/(ab)<(.361Q/a+.8/a)/\sqrt X\).
The selected lift independence and unrestricted moving-subspace
radial correction then give a nonzero symmetric tuple of separately
singular outside coefficients, spanning at most \(e_0\) dimensions.

In the sequential estimate on \(R_0=r-a\) pairs,
\(q=f_0+z<.825\sqrt N\), \(N-R_0+a<1.002Qb\),
and \(k'>.99a,\ M>.49a^2\) by the same rank-locus count.
Indeed \(Q/a\le\epsilon^2/50000\) and \(L/b\le1+1/X\).
Thus \(b-2q>.959b\) and the left exceeds \(.46a^2b\).
The right divided by \(a^2b\) is at most
\[
  .827\sqrt{Q/a}+.16<.162,
\]
a contradiction. A full ordinary tangent minor interpolated in its
factor coordinates on \(\{0,\ldots,2abc\}\) gives the integer witness.
No statement for \(Q\) or aspect outside the stated conditions follows.

## An explicit approaching-coefficient-one ray (M)

For every sufficiently large integer \(u\), take
\[
 a=4u^4,\quad b=16u^6-2000u^5,\quad c=4u^2L .
\]
Use \(\epsilon=120/u\). These are strict sorted H3 dimensions
for all sufficiently large \(u\). The floor identity gives
\[
 Q=\frac{1}{L}\left\lfloor\frac{ab}{1+4u^2}\right\rfloor
   =u^2-\tfrac12+O(u^{-1}).
\]
For this expansion use
\(ab/L=a/(1+(a-2)/b)\) and
\((a-2)/b=1/(4u^2)+O(u^{-3})\); the floor changes \(Q\) by
less than \(1/L\).
Thus \(Qb/a^2=1-125/u+O(u^{-2})\le1-\epsilon\).
Also \(a\epsilon^4=4\cdot120^4>10^8\) and
\(\epsilon^2a/50000=1.152u^2>Q\);
the lower bound \(a^2/(120Q)\le b\) follows from the ratio tending
to one. The canonical index is \(t=u^2-1\): \(E>tL\), while
\(f(u^2)-E=(1/2+O(u^{-1}))L-u^2(u^2-1)>0\).
So this ray lies in strict negative layers with unbounded index.
It is outside the earlier packet's fixed-\(\epsilon\) high-aspect
coefficient-one certificate: for \(\zeta=1-Qb/a^2\),
\(X\zeta^2\to62500\), while that theorem needs at least \(10^{12}\)
even with the best choice of \(\epsilon\le\zeta\).
It is also outside that packet's all-\(c\) corollary since
\(a/X^2\to1/4\). No claim of disjointness from all other archived
constructions is made.
