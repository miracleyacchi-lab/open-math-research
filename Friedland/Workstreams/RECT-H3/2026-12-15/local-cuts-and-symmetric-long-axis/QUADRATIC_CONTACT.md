# An aspect-independent quadratic contact obstruction

**M.** Assume strict H3 and put \(Q=E/L\). Suppose
\[
             a\ge100,\qquad b\ge4a,\qquad
             \tfrac32\le Q\le \sqrt a/2 .
\]
A noncontained generic obstruction, of any support rank, requires
\[
        M=m+j>\min\{b/2,\ a^2/(128 Q^2)\}.
\]
There is no upper aspect bound. The test includes \(3L/2\le E<2L\) and is uniform in \(\sigma\). It excludes a range of obstruction dimensions, not all formats in the hypothesis.

Use the relation-rank and local Grassmann cuts and the same movement and pure-arm inputs as in the all-support arithmetic application. Write \(N=ab,\ Y=Q-1\). We have \(Q/a\le1/20,\ L\le5b/4\). Since \(E=\lfloor NL/(L+c)\rfloor\), we have \(c>N/(Q+1/L)-L\), hence \(c>E\): indeed \((Q+1/L)(Q+1)L<N\) by \(1/L<Q/100,\ Q+1\le5Q/3,\ Q^2\le a/4\). Consequently \(p<c\). Take \(S=P^\perp\), \(H=E-p,\ w=L-M,\ y=p,\ s_*=y-w\). For \(w\le L\) we have
\[
       \frac{w}{c-w}<\frac{(5/4)(1.01)Q}{a-(5/2)(1.01)Q}
                         <\frac{1.5Q}{a}.
\]
Movement gives \((c-w)(H-m)\le(r-c)m-\nu-\sigma\le cYm\), since \(r=cQ+\sigma/L,\ m\le L\). Therefore \(H\le Q(1+1.5Q/a)M\).

Assume \(M\le\min(b/2,a^2/(128Q^2))\). Then \(M\le w\) and \(y\ge Qw(1-1.5Q/a)\). Put \(t=\lfloor 2a/5\rfloor,\ \alpha=w/y,\ e=\lfloor t\alpha\rfloor+1,\ v=t-e\). Thus
\[
 \frac1{2Q}\le\alpha\le\frac{1+2Q/a}{Q},\qquad
 \frac1{2Q}<\frac et<.72,\qquad ts_*>vy.
\]
Here \(\alpha\ge w/E\), and \(e/t\le 1/Q+2/a+1/t\) with \(t\ge .39a\). The normalized product \((e/t)(1-e/t)\) exceeds \(.30/Q\), by concavity at the two endpoints (at .72 the product is .2016). Thus
\[
     ev-t>(.30\cdot .39^2-.4/20)a^2/Q>.025 a^2/Q.
\]
On the other hand,
\[
 eH-tM\le [(1+2Q/a)(1+1.5Q/a)-1]tM+1.075QM
       \le 2.535 QM<.025a^2/Q .
\]
In particular \(e(H-v)\le t(M-1)\), precisely the local line-cut inequality for \(v\le H\). If \(v>H\), replace the cutting plane by all of \(S\); in either case the \(t\) lines have span dimension at most \(v\) and the shortest-prefix argument yields coefficient rank at most \(\lfloor vw/s_*\rfloor+1\le e\). This argument only requires \(ts_*>vy\), not minimality of \(t\).

The pure first part has dimension \(X\le H(a-1)/(E(1-2/b))\) by the transposed fractional arm interpolation (5), applied to \(B_i\subset S\). Its elementary floor proof uses \(1\le E/(a-1)<b\), true since \(r>b\). Hence \(X\le1.075a/(2(1-2/b))<.55a\). The second projection has rank at most \(M\le b/2\). This gives both disjointness gates \(t\le a-X,\ t\le b-n_2\).

Finally \(K>.90a\) for the own-quotient cutoff: \(k=K\) requires \((a-1-k)(b-1-k)<E-L=(Q-1)L\), hence \(a-1-K<(5/3)(Q-1)\). We have \(R_0=N-f(t)+1>N/2\) and \(e<.288a\), so for every \(1\le e'\le e\) we have
\[
  (2K-e'+1)R_0>(1.8-.288)aN/2>e'(N-e').
\]
This contradicts (5) of the local Grassmann cut. No axis-stationarity or bounded-rank conjecture is assumed.

# All-rank corollary in the small-deficit interval

Combining the aspect-independent quadratic contact obstruction with the old normalized vertical shadow gives unconditional H3 for
\[
    a\ge1000,\quad b\ge4a,\quad
    3/2\le Q=E/L<2,\quad 25Q b\le a^2.
\]
The last condition is in particular implied by \(ac\ge25b^2\), since \(Q\le ab/(L+c)\). No support-rank or surplus assumption occurs. This is a sufficient region, not the entire small-deficit case.

Indeed any defect would have \(p<c\) and, by the previous note and \(H\le Q(1+1.5Q/a)m\), would require
\[
  \frac mb\ \ge\ \frac M{1.003 Q b}
       >\frac{1}{1.003 Q}\min\left(\frac12,\frac{25}{128Q}\right)>.048 .
\]
Fractional pure-arm interpolation on \(J_i\) bounds its pure second part by \(H(b-1)/(E(1-2/a))\), so the first projection has rank at least
\[
 m\left[1-\frac{(1+1.5Q/a)(b-1)}{(1-2/a)L}\right]
 \ge m\left[\frac{a-1}{L}-2.85 Q/a\right]
 > .684\,am/b .
\]
The numerical bound uses \((1.5+2/Q)/(1-2/a)<2.85\), \(L\le1.25b\) and \(Q/a\le a/(25b)\). For any marked rank \(k\), \(a-1-k<(5/3)(Q-1)<5/3\) by the own-quotient threshold, and hence \(a-1-k\le1\). The nonvertical rank \(\delta\) is thus \(>.684\,am/b-1>.66\,am/b>.03a\), since the full Hessian kernel projects to dimension at most \(a-1-k\) on the first side.

Now \(n=N-p\ge N-E>.9975N\) and \(n\le N\le a^3/37.5\). The normalized shadow can use degree \(9\) since \((.03a)^9/9!> a^3/37.5\) for \(a\ge1000\). It implies
\[
       .66\cdot25\,Q/a < \delta/m
              \le 10 L H/(nm) < 12.58 Q/a ,
\]
impossible. All inputs are those of the preceding quadratic obstruction and the normalized vertical shadow in contact-planes-and-global-negative-peeling/CONTACT_PLANES.md at f365461f461b6ee9371d49c8a32fa70b0e8183e0. This excludes the hypothetical generic defect; a nonzero full tangent minor and the usual interpolation give the integer-grid conclusion.
