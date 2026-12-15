# First layer through b < (4/3)a² using the exact radial excess

**M.** For every fixed \(0<\varepsilon<1/3\), and all sufficiently large \(a\) depending on \(\varepsilon\), strict H3 holds throughout
\[
                    0<E-L<L,\qquad b\le(4/3-\varepsilon)a^2 .
\]
No extra hypothesis on corank or projected contact rank is imposed. This strengthens the independent through-1.1 theorem in LONG_NEAR_SQUARE.md. Use its literal notation and input lemmas.

## A sharper one-component lex estimate when the number of jets is linear in a

In a normalized frame component with \(k\ge(1-\eta)a\) distinct linear leading terms, take \(\eta<1/20\) fixed. Each group of \(n\) scalar radial leading terms (grouped by unused variables) contributes shadow size at least that of its lex initial segment in \(\rho=k+1\) variables, the extra coordinate being the homogenizing variable, as in CONTACT_SHADOW. The applicable \(n\le N=ab\) is \(O(\rho^3)\). For large \(a\) compute the lex segment and its shadow in degree 4, since the degree-4 total exceeds \(N\); homogenizing to any larger degree only multiplies the lex segment by a common power of its first variable. All the first \(n\) lex terms of degree 4 contain one of the first \(L_0\) variables for some absolute \(L_0\) (for instance 30 in the present range): their count is \(\binom{\rho+3}{4}-\binom{\rho-L_0+3}{4}\sim L_0\rho^3/6\). Partition the segment by the smallest index \(i\le L_0\) of a variable present, remove one copy of that variable in each term, and shadow by variables of index at least \(i\). The resulting shadows have disjoint smallest indices after putting back the removed factor. Each is a degree-3 shadow in at least \(\rho-L_0+1\) variables and has size at least \((\rho-L_0+4)/4\) times its input size by the standard weighted monomial counting bound (send weight \(\alpha_j+1\) in direction \(j\), total \(\rho-L_0+4\), with each degree-4 image receiving at most 4). Hence the *excess over the baseline* is at least \((k-O(1))n/4\), uniformly for all \(n\le N\). The actual one-component gradient proof now gives the inequality
\[
 \frac{k-O(1)}4\,r\ \le\ wH-\dim\mathcal U_J ,
\]
retaining the exact radial upper bound instead of replacing its right side by \(wH\). This works label by label for the maximum-rank witness from the old second projection.

## Reductions and actual transpose incidence

Use the previous below-square theorem for \(\beta<.99\); and G61 §4 for \(\beta\ge.99,\ \tau\le.65\), where it has a strict fixed margin. The top levels \(E=2L-2,2L-1\) are archived. Hence suppose \(.99\le\beta\le4/3-\varepsilon,\ \tau\ge.65,\ E\le2L-3\). We have \(c\asymp a^3,\ p<c,\ w\le L-m,\ H<(2+O(a^{-1}))m,\ n_2\ge(1-3/a)m\) exactly as in LONG_NEAR_SQUARE. Everything there through its small-contact exclusion and transpose determinantal bound applies. In particular:
- \(m<20\) is excluded by short selections; the length is bounded (the lower ratio \(d/L\) is fixed), so (10) applies without assuming \(n_1>0\).
- For \(20\le m\le a\), \(e=s-a+2=\Omega(b)\), and the right side of (1) there divided by \(e\) is \(a+O(m)\). Thus one matrix gives \(k\ge.49m\), and degree \(\lceil a^{1/3}\rceil\) excludes this case.
- Whenever \(a\le m\) and \(e=\Omega(b)\), the same inequality proves existence of one matrix with \(k\ge(1-\eta)a\) for any fixed \(\eta>0\): assuming rank at most \(\lfloor(1-\eta)a\rfloor\) gives left side \(\Omega_\eta(am)\) after dividing by \(e\), while the right side is \(a+O(m)\). For \(m\le .01b\), \(e=\Omega(b)\) follows directly from \(s=d-u+j\); using \(wH\le(2+o(1))bm\) and even the cruder degree-4 bound contradicts \(m\le.01b\). Only \(m>.01b\) remains.

## Hard first-projection case and the exact upper term

Fix small \(\gamma>0\) depending on \(\varepsilon\). If \(n_1\ge\gamma a\) for \(m>.01b\), use the pinned first-axis aggregate argument: \(m\le L\sim b\), so \(n_1/m\ge(\gamma/2)a/b\); \(s_0=\min(s,\lfloor A/3\rfloor,\lfloor B/(2A)\rfloor)\gg a w/L\), and the final contradiction follows as in LONG_NEAR_SQUARE. Otherwise \(n_1<\gamma a\). Put \(x=m/b>.01\) and \(\zeta=\beta(\beta-\tau)/(\beta+\tau)\). With \(v=E/B\), choose the actual arm ratio \(v'=t/e'\) furnished by the same Farey/pencil choices as there (here \(e'\) is the auxiliary code dimension, not the transpose frame dimension). Their raw rounding bounds give both
\[
 \frac ba\,\frac{v-v'}v\le\zeta+O(a^{-1}),\qquad
 \frac{n_1}{m}\frac ba\ge 1-\tau(1-x)-\zeta-O(a^{-1}).
\]
For proper Farey endpoints the first follows from \(a/(qQ)\le1-u_f+O(a^{-1})\) and \(v=1+u_f\), \(u_f=\tau/\beta+O(a^{-1})\); the second uses \(H/m\le1+C_wY\) and the movement estimate with \(w/L\le1-x+O(a^{-1})\). Exact and upper-endpoint cases either have zero rounding or the prior \(O(a^{-1})\) normalized loss with \(\tau=\beta+O(a^{-1})\). The interpolation gives \(H\ge v'(m-n_1)\).

Since \(x>.01\), low \(n_1\) implies \(1-\tau(1-x)-\zeta\le100\gamma+O(a^{-1})\). Also \(\beta^2\le\beta+\tau\) throughout \(\beta\le4/3,\ \tau\ge.65\). Therefore \(\zeta\le(\beta-\tau)/\beta+O(a^{-1})\), using \(\tau\le\beta+O(a^{-1})\), and
\[
 x\le x_0+O(\gamma)+O(a^{-1}),\qquad x_0=1-1/\beta .
\]
In particular \(x\le1/4+O(\gamma)+o(1)\), and \(e=s-a+2=\Omega(b)\), since \(s\ge d-(1+O(1/a))m\), \(d\ge .65a^2\), and \(b\le(4/3)a^2\). Thus a transpose jet witness of size \(k\ge(1-\eta)a\) exists here.

The exact radial upper excess is
\[
 wH-\dim\mathcal U_J=(w-c)H+rm-\nu-\sigma
 \le (r-cv'+wv')m+(c-w)v'n_1 .
\]
The equality uses \(\dim\mathcal U_J=\nu+\sigma+cH-rm\) in the non-full-support case \(p<c\). The inequality follows from the actual pure arm estimate above and \(c>w\). Now \(r-cv=-a^2+O(a)\), by \(rL-cE=\sigma\), \(A=a-1\) and \(\sigma<L+c\). Also \(c/a^2=(b/a)/v+O(1)\), so the raw Farey bound gives \(c(v-v')/a^2\le\zeta+O(a^{-1})\). Finally \(wv'/a^2\le(\beta+\tau)(1-x)+O(a^{-1})\). In units of \(a^2b\), this makes the exact upper excess at most
\[
 x[(\beta+\tau)(1-x)-1+\zeta]+O(\gamma)+o(1)
 \le x[2\beta(1-x)-1]+O(\gamma)+o(1).
\]
For the second inequality use \(1-x\ge1/\beta-O(\gamma)-o(1)\) and hence \(\zeta\le(\beta-\tau)(1-x)+O(\gamma)+o(1)\). If \(x_0<0\), the assumed \(x>.01\) is impossible once errors are small enough. Otherwise \(x[2\beta(1-x)-1]\) is increasing up to \(x_0\) since \(3-2\beta>0\). At \(x_0\) it equals \(x_0\), which is bounded strictly below \(1/4\) by a fixed margin depending on \(\varepsilon\). Choosing \(\gamma\) then \(\eta\) sufficiently small, the sharper one-component lex lower bound in these units tends to at least \((1-\eta)/4\), strictly greater than the upper bound. This contradicts the actual radial inequality.

The resulting full ordinary tangent rank gives the required bounded integer grid by the degree bound for a literal maximal minor. No numerical rank experiment is used in this proof.
