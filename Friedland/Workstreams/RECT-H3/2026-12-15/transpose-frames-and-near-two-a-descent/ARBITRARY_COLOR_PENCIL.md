# Arbitrarily many useful colors in the actual lower two-column pencil

Work over \(\mathbb C\). Put \(N=ab\), \(L=a+b-2\), \(E=N-r\), \(D=2b-E\), and assume \(0\le D\). The construction is a pure-arm independence statement for genuine radials, not a prescription of independent abstract quotient spaces.

## M. Actual arbitrary-color interpolation

Let \(e,q\) be integers with \(1\le q\le e\), set \(t=2e-q\), and assume
\[
 a\ge q+5,\qquad t\le\min(b,r),\qquad e D\le qb. \tag{A}
\]
Then, for general actual marks \(x_i,y_i\), the \(t\) pure second-factor tangent arms \(x_i\otimes(B/\langle y_i\rangle)\), each tensored with a suitable auxiliary \(e\)-vector \(z_i'\), project to a direct sum in \(W^*\otimes\mathbb C^e\), where \(W^*=(A\otimes B)/\langle x_i\otimes y_i:1\le i\le r\rangle\). In particular the actual equivariant contact spaces satisfy
\[
                              t(m-n)\le eH
\]
in the notation of [G61 Farey proof](https://github.com/miracleyacchi-lab/open-math-research/blob/478de28905779e9ce320965f23dfab3474190183/Friedland/Workstreams/RECT-H3/2026-12-15/multi-shared-descent-and-quadratic-short-axis/FAREY_FIRST_LAYER.md). Condition \(eD\le qb\) is \(tb\le eE\), slightly stronger than the necessary dimensional ceiling \(t(b-1)\le eE\).

For the specialization take \(\theta_i\) to be the distinct \(t\)-th roots of unity. Use \(q+5\) first coordinates consisting of the functions
\[
                   1,\ X,\ X^{e-q},X^{e-q+1},\ldots,X^{e+1},\ w^*,
\]
where \(x_i\) has the stated monomial values at \(\theta_i\) and zero \(w\)-coordinate. If two monomial functions coincide, their coordinate axes are still separate; this does not affect validity. Take \(w\) to be the last unit axis and the \(t\) selected second factors to be distinct coordinate vectors. Use \(z_i'=(1,\theta_i,\ldots,\theta_i^{e-1})\). All extra first coordinates, if any, may be zero at these selected marks.

In a nonselected second column pick any polynomial \(P(X)=\sum_{j=0}^{q-1}p_j X^{e-q+j}\). Use the first-factor two-dimensional quotient determined on our coordinates by the two functionals with monomial parts
\[
                          f_1=1,\qquad f_2=X^e-P(X),
\]
and add \(w^*\) to \(f_2\). These functionals are independent because the first one is nonzero and the last coordinate separates them. A basis of their kernel gives \(a-2\) genuine radial partners of that coordinate column. In a selected column \(i\) use instead the two functionals with monomial parts
\[
                   f_1=X-\theta_i,\qquad
                   f_2=(X-\theta_i)(X^e-P(X)),
\]
again with \(w^*\) added to \(f_2\). Both kill \(x_i\). Use \(a-3\) genuine radial partners forming a basis of the quotient kernel modulo \(x_i\), and include the selected own radial \(x_i\otimes y_i\). This again gives \(a-2\) genuine labels in that column. All evaluations and kernels here are in fixed first coordinates and fixed second coordinate columns; all their radials are chosen simultaneously.

Write a conormal on a nonselected two-dimensional auxiliary pencil as polynomials \(u,v\) of degree \(<e\). It annihilates all \(t\) indicated pure lines exactly when
\[
                u(X)+(X^e-P(X))v(X)\equiv0\pmod{X^t-1}.
\]
At degrees \(e,\ldots,t-1\) in the residue, writing \(v(X)=\sum_k v_k X^k\), the conditions are
\[
                v_k=\sum_{j=0}^{q-1}p_j v_{k+q-j},
                            \quad 0\le k\le e-q-1.
\]
All terms of degree \(\ge t\) reduce to degree at most \(q-1<e\) and therefore contribute nothing to these conditions; the terms below \(e\) determine the unique \(u\). (When \(q=e\) there is no recurrence and \(u\) is still uniquely determined.) The highest \(q\) coefficients of \(v\) are free. Moreover one may prescribe any \(q\) distinct nonzero scalars \(\lambda_1,\ldots,\lambda_q\) by choosing \(p_j\) so that
\[
            1-\sum_{j=0}^{q-1}p_j Z^{q-j}
                           =\prod_{\ell=1}^q(1-Z/\lambda_\ell).
\]
Then the geometric coefficient vectors \(v_k=\lambda_\ell^k\) are \(q\) independent solutions, hence span the annihilator evaluations on \(w\otimes\mathbb C^e\). In particular the \(t\) pure lines are independent. In selected column \(i\), all the other pure lines are exactly the corresponding subset of these independent nonselected lines, scaled by their nonzero \(\theta_j-\theta_i\), using the same \(P\). They remain independent and the same \(q\) evaluations on \(w\) are available: a conormal annihilating all \(t\) nonselected evaluations annihilates their scaled subset without changing its evaluation on \(w\). This verifies the one-deleted-line interface exactly.

The baseline uses \((a-2)b\) actual labels and is independent jointly with all selected pure arms, by the column decompositions. To add the \(D\) extra radials, choose once \(e\) distinct nonzero scalars \(\lambda_\ell\); their Vandermonde evaluations are a basis on the auxiliary space. In each column choose its \(q\) nodes from this basis by taking consecutive blocks of \(q\) in one cyclic list, so each basis color is available at least \(\lfloor qb/e\rfloor\ge D\) times. Append \(D\) true radial products with common first factor \(w\), and with second vectors forming a \(b\times D\) matrix whose every \(D\) rows are independent. In any relation involving these new radials, project to a fixed column and evaluate at any of its assigned conormal colors. For each color the resulting scalar equation is the appropriate row of this full-spark matrix against the \(D\) coefficients at that auxiliary color. At least \(D\) such rows occur for every color, hence all new coefficients vanish. This gives genuine independence with exactly \(r=(a-2)b+D\) actual radials. The nonzero minor proves the general case and implies \(t(m-n)\le eH\) because all the pure contact components lie in \(S\).

## M. Quadratic rounding loss up to and above the square

The actual H3 conclusion of the shrinking-margin result remains true if its **Farey loss** is replaced by
\[
                            \mathcal G(\beta,\tau)
                       =\frac{\beta^2-\beta\tau+2\tau^2}{\beta+\tau}.
\]
More precisely for all sufficiently large \(a\) (absolute threshold), strict first-layer \(0<d=E-L<L\) has full tangent rank if
\[
                              1-\mathcal G(\beta,\tau)\ \ge\ 1000/\sqrt a ,
                              \qquad \beta=b/a^2,\quad \tau=d/a^2. \tag{Q}
\]
This invokes the audited actual frame-shadow and long radial elimination, not an independent formal checker. It is strictly stronger than the corresponding G61 Farey gate when \(0<\tau<\beta\), since the difference between the old loss and the new one is \(\tau(\beta-\tau)/(\beta+\tau)>0\).

For the reduction \(\beta\le1/500\), or \(d\le a/24\), apply the already pinned LONG_RADIAL or AXIS_SUM regimes exactly as before. Otherwise \(\beta>1/500\), \(d>a/24\); and \(\mathcal G\ge(13/20)\beta\) (put \(z=\tau/\beta\) and check the discriminant of \(2z^2-(33/20)z+7/20\) is negative), so \(\beta\le20/13\). All normalized \(O(a^{-1})\) errors in the movement estimate are uniform on this range; in particular \(p<c\) and the movement loss is at most \(\tau+O(a^{-1})\).

If \(E>2(b-1)\), the previous uppermost pencil covers the comparison with normalized movement loss \(\tau+O(a^{-1})\). Here \(|\tau-\beta|=O(a^{-1})\), so this is \(\mathcal G+O(a^{-1})\). Otherwise \(D\ge2\), take
\[
             q=\min(a-5,\lfloor D/2\rfloor),\qquad
             e=\lfloor qb/D\rfloor,\qquad t=2e-q.
\]
These obey (A): \(D<b\), \(e\ge q\), \(t\le b<r\), and \(eD\le qb\). Set \(B=b-1\), \(v=E/B\), \(v'=t/e\). Put \(s=D/b<1\). We have
\[
 0\le v-v'=\frac E{b(b-1)}+\left(\frac qe-s\right)
               \le O(1/b)+\frac{s^2}{q-s}.
\]
The floor bound is obtained from \(e>q/s-1\). When \(q=a-5\), multiplication by \(b/a\) makes the final term at most \(\beta s^2+O(a^{-1})\); otherwise \(q\ge D/3\) and \(D=O(a)\), so that term after scaling is \(O(a^{-2})\). Thus in all cases normalized loss from lowering the arm ratio is at most
\[
 \frac ba\frac{H}{m}\frac{v-v'}{vv'}
      \le \frac{\beta(1-\tau/\beta)^2}{1+\tau/\beta}+O(a^{-1}).
\]
Here \(s=1-\tau/\beta+O(a^{-1})\), \(H/m\le v+O(a^{-1})\), and \(v'=v+O(a^{-1})\), and the estimates are uniform. The normalized baseline \(A/L\), \(A=a-1\), costs only \(O(a^{-1})\) compared with \(a/b\). Combining with the movement loss gives precisely \(\mathcal G+O(a^{-1})\), hence \(n/m\ge (a/b)(500/\sqrt a)\) for all large \(a\) under (Q).

The earlier shrinking-margin completion applies with the harmless change \(\beta\le20/13\): at large contacts \(m\ge .1\sqrt{ab}\) we have \(n\ge50/\sqrt{20/13}>40\). Since \(d/B<1+o(1)\), the rank error \(2d/(nB)+2A/(s_0B)<.05\) eventually, and useful components have at least 20 distinct leading variables. Use shadow degree \(z=\lceil a^{1/4}\rceil\), so \(\binom{20+z}{20}\gg N\). The same frame bound \(s_0\ge.0009 a w/L\) and geometric factor \(a^2r/(bL)=\Omega(a)\) give the original post-cancellation divergence \(\Omega(a^{1/4})\). For small contacts the exact long radial compression and sequential incidence are unchanged: \(b\asymp a^2\), \(t_*<.42\sqrt{ab}\), and any \(n>0\) suffices. This excludes defects throughout (Q), and the genuine full tangent minor interpolates on the fixed integer grid as usual.

As a concrete improvement near the square, if \(\tau\le1-4000/\sqrt a\) but \(\tau=1-O(a^{-1/2})\), then \(\beta\le1+a^{-1/4}\) is allowed by (Q) for large \(a\): the extra term \((\beta-\tau)^2/(\beta+\tau)=O(a^{-1/2})\) with coefficient tending to \(1/2\). The previous linear Farey penalty required \(\beta-1=O(a^{-1/2})\) in this regime. This does not close the zero projection margin at \(\tau=1\) or all first-layer dimensions.
