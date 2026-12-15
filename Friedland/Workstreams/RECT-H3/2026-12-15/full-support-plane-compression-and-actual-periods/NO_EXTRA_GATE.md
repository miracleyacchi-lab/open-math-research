# No separate aspect or upper ratio gate in the shrinking-margin criterion

**M.** In strict H3 let \(a\ge10^{30},\ Q=E/L\ge2\) and
\[
               1-Qb/a^2\ \ge\ 200\sqrt{Q/a}.
\]
Then the actual critical tangent sum is onto and gives the integer witness.
This combines existing theorems for small aspect with an extension of
[SHRINKING](SHRINKING.md); notably no separate condition \(Q\le a/300000\)
or \(b\ge a^2/(120Q)\) remains.

Write \(\theta=Q/a,\ \Gamma=\sqrt\theta,\ X=b/a\). The displayed condition
itself implies \(\theta<1/40000\), since \(Qb>0\).
If \(b<a^2/(120Q)\), use HIGHER_LAYERS of the prior packet with
\(\epsilon=1/2\) whenever \(X\ge4\cdot10^{12}\).
For smaller \(X\), QUADRATIC_ASPECT gives all \(c\), since
\(a\ge10^{30}>\max(700X^2,3120X)\).
Thus assume \(b\ge a^2/(120Q)\), so \(X>1000/3\).

The movement and rounding estimates of SHRINKING hold with
\(C_*<1.00003\): indeed \(\xi\le\theta(1+121\theta)\),
\(C_*-1\le\theta(1+124\theta)\), and \(1/t<(1+2\theta)/a\) because
\(v+1<1.504Q\). In the full-support branch one still has \(Q^2>a/2\),
using \(\xi\le1.004Q/a\) and \(c\le E\).
The same product bound gives
\(nL/(am)\ge\zeta-126\theta-\mathbf1_{p=c}/Q-1/a\ge198\Gamma\)
as \(126\Gamma\le.63\), \(1/Q\le\Gamma\) in the full-support branch,
and \(1/a<.1\Gamma\).
Here \(\zeta=1-Qb/a^2\).

Suppose \(m\ge.36\sqrt N\). Then \(n>71Q\) since
\(L/b\le1.003\) and \(b\le a^2/Q\).
The small-frame rank-locus incidence is still valid:
\(d/(AB)<.000026\) implies the old codimension obstruction to ranks
at most \(.99A\) is unchanged, and \(R_{\rm old}>.99AB\).
Its inequality gives \(h_0>.95s_0n\), since
\(2d/(nB)+2A/(s_0B)<.05\) for \(X>1000/3,\ n>71Q\).
Apply the same aggregate shadow with the same two choices of \(z\)
(\(40\) for \(Q\ge a^{1/10}\), \(\lceil a^{1/10}\rceil\) otherwise).
The normalized monomial comparison is unchanged.
For the first choice \(s_0>.6w/(\Gamma L)\); for the second
\(s_0>.6(z+1)w/(\Gamma L)\). For the \(s\) term use its prior lower
bounds (\(s>D w/C_*\) or \(s\ge c-L\)); in both cases
\(\Gamma L>(1000/3)\sqrt{2a}\).
The \(\lfloor A/3\rfloor\) term has these bounds since
\(\Gamma\ge\sqrt{2/a}\).
For the \(\lfloor B/(2A)\rfloor\) term, use
\(\lfloor B/(2A)\rfloor\ge1/(240\Gamma^2)-2\):
\(144\Gamma+480\Gamma^2<1\) for the first choice, and
\(144(z+1)\Gamma+480\Gamma^2<1\) for the second by
\(\Gamma<a^{-.45}\). Thus \(ar/L^2>.99Q\) (indeed it is at least
\(Q[(1+1/X)^{-2}-1/X]\)) gives the same contradiction:
even the smaller \((.45/41)(.6)(198)(.99)>1.29\) exceeds \(1.00003\).
This yields \(m<.36\sqrt N\).

Finally \(m/L<.01972\), so \(s_Z>.960DL\).
With \(e_0=\lfloor .8\sqrt N\rfloor\), the previous strict relation-budget
comparison holds, because \(.960(.799/.36)>2(1.00003)\).
The plane selection and moving radial corrections are unchanged.
In sequential incidence \(q<.855\sqrt N\), \(b-2q>.906b\),
\(N-R_0+a<1.01Qb\), \(k'>.99a\), \(M>.49a^2\).
The left side exceeds \(.44a^2b\), the right divided by that normalization
is at most \(.864\sqrt{Q/a}+.16<.165\). This ends the contradiction.
The full genuine tangent minor gives the grid by the same interpolation.
This still leaves all parameters failing the displayed margin unresolved.
