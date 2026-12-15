# Analytic residue-two Cauchy modules for every odd denominator

**M.** In strict rectangular H3 keep \(d=E-L\). Suppose
\[
 a\ge5,\quad v\ge3\ \text{odd},\quad m\ge2,\quad
 n\ge\max\{a-2,m\},\qquad d=vn,\quad E=(vm+2)n .
\]
Then the genuine critical tangent sum is full and an integer-grid witness exists. This extends the adjacent-integer analytic note to reduced numerator \(q=2\), with \(v\) unbounded. No finite field seed is needed. Use the same literal graph, Cauchy columns, rank induction, and Gale assembly, now \(Z=vm+2\).

## Analytic seed at \(m=2\)

There are \(v+2\) target coordinates: the first \(v\) are pure \(T_{s,-}=e_s^t\), the other two are mixed with row sums one; choose their two-row matrix with every pair of columns independent, each entry nonzero. Such a matrix may be taken on the affine space of row sums one by normalizing two generic rows.

Write \(z_\ell=2\ell+j\), \(j=\lfloor2\ell/v\rfloor\). Choose \(2\ell\) of the marked Gale columns in pairs \(e_g,e_g\). If \(j=0\), the constant+pure row tests decide each coordinate pair independently as above. Otherwise write the remaining \(j\) Gale columns \(b_p=(b_{gp})_g\), with independently adjustable coordinates. In pure coordinate \(s\), retain \(j\) free coefficient values \(\mathbf u_s=(u_{ps})_{p=1}^j\) on these columns. At the generic pure target \((t_s,w_s)\), the two coefficients on each pair are then uniquely determined by the constant and pure rows, and the first is
\[
     \frac{\sum_{p=1}^j b_{gp}(d_{2g}-d_p)u_{ps}}{d_{1g}-d_{2g}} .
\]
This is the same elimination as the adjacent case; the other coefficient is minus the first minus \(\sum_p b_{gp}u_{ps}\). For either mixed target, in Gale row \(g\), the contribution from pure coordinate \(s\) has a simple pole only when the pure limit lies on line \(g\), the affine line through its two marked points. The residue is a nonzero factor (depending on the mixed target and \(g\), not on \(s\)) times \(T_{*,s}\lambda_{g,s}(\mathbf u_s)\), where \(\lambda_{g,s}\) has coefficients \(b_{gp}(d_{2g}-d_p)\) with an overall nonzero \(g,s\) scale from the simple pole. All \(d_{2g}-d_p\) at an incidence are nonzero if shared marked points avoid the pair lines, which we impose. Both mixed targets avoid all pair lines and all marked nodes; the factor \(d_{1g}^*-d_{2g}^*\) is thus nonzero. The formula follows by substituting the displayed coefficients exactly as before.

If \(j=1\), then \(\ell<v\le2\ell\). Assign each of the \(v\) pure targets to a pair line, at most two targets to every line. Choose generic distinct pure limit points on their assigned lines but no other pair line. Perturb \(w_s\) by a common small \(\epsilon\). The limit after multiplying the mixed equations by \(\epsilon\) is row-block diagonal by pair line. In each block its relevant one or two mixed columns are independent by the chosen two-row \(T\). The scalar residue coefficients are nonzero by \(b_{g1}\ne0\) and the preceding setup. Therefore the mixed map kills every \(\mathbf u_s\).

If \(j=2\), then \(\ell=v\). Choose the \(v\) pair lines in general position with all chosen intersections having distinct \(\tau\)'s and no triples. Put pure limit point \(s\) at the intersection of lines \(s,s+1\) cyclically. Since \(v\ge3\), these are distinct points and every line has exactly two pure incidences. Again perturb \(w_s\) by \(\epsilon\). In each Gale row the two mixed equations at their scaled limit isolate the two incident \(\lambda_{g,s}\) values, by inverting the \(2\)-by-\(2\) submatrix of \(T\). In each pure coordinate \(s\), the two resulting covectors \(\lambda_{s,s},\lambda_{s+1,s}\) on its two free coefficients are independent for generic \(b_{gp}\): all coefficient multipliers are nonzero and one can grant separately to these two \(g\)'s independent coordinate rows to witness a nonzero determinant for that \(s\). These finitely many rank opens intersect; no one choice needs to witness each determinant alone. Thus every free coefficient vanishes in the scaled limit. A full-column minor persists at some actual nonzero \(\epsilon\), proving the seed. The large-module induction completes all \(m\ge2\), maintaining independence for every selected subset.

## Assembly with small modules

Write \(\eta=a-2\), \(t=\max\{\eta,m\}\le\eta m/2\) (using \(m\ge2,\eta\ge3\)). Then \(n\ge t\), \(b=(Z-v)n-\eta\), and \(b-d\ge 2n-\eta\ge\eta\), so the actual graph again uses \(u=a-3=\eta-1\) and no spare graph coordinates. Take \(n-t\) large modules and \(g=tv+\eta\) small indicator modules of total size \(tZ-g=tv(m-1)+2t-\eta\). This total lies between \(g\) and \((m-1)g\), by \(t\ge\eta\) and \(2t\le\eta m\), so choose sizes in \([1,m-1]\). Place all \(z_\ell\le vm+2\le g\) selected labels in distinct small modules.

For a subset of \(x\) labels, each large module gives \(vx\). With \(q_j\in\{0,1\}\) labels in small module \(j\), its rank is at least \(\min(x-q_j,C_j)\), \(C_j=\ell(b_j+1)\le\ell m\), as in MODULES. For \(x\le\ell m\) the lower bound summed over the small modules is at least
\[
    \frac{x}{\ell m}\sum_j C_j-x
       =tvx+(2t/m-1)x\ge tvx .
\]
For \(x>\ell m\) each module saturates, and \(\sum_j C_j=t\ell Z\ge tv x\). These are all subset inequalities, and Hall--Rado, actual normal cuts, and disjoint packet assembly apply exactly as in the adjacent theorem. They prove full original tangent rank, not a local dimension-comparison substitute. A full ordinary minor of degree at most \(2abc\) gives the integer-grid witness.

**O.** This concerns the reduced fraction \(2/v\) and no other numerator; it does not resolve all low-axis formats or the separate near-resonance Fourier endpoint.
