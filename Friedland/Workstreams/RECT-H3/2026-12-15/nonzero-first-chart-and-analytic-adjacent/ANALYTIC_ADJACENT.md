# Analytic adjacent-integer Cauchy modules with arbitrary denominators

**M.** In strict rectangular H3 let \(d=E-L\). Suppose
\[
 a\ge5,\quad v\ge2,\quad m\ge2,\quad n\ge \max\{2(a-2),m\},\qquad
 d=vn,\quad E=(vm+1)n .
\]
Then the true ordinary critical tangent sum is full, hence the required integer-grid witness exists. There is no upper bound on \(v,m,n\) and no congruence on \(c\) beyond the displayed \(E,d\). In particular at \(a=5,m=2,n\ge6\), the theorem applies arbitrarily close to the high-normal strip, \(d=b+3-n<b-1\), with \(v\) wholly unbounded. This is the residue-one half of the general coupled Cauchy method, with a new analytic local seed and smaller-height graph assembly.

Use the actual multiple-cut graph theorem
(Friedland/Research/2026-12-04/multiple-cut-gale/PROOF.md, blob ce60231807e53e197fd3cd7c1a4c71a4fe1a6fe1) and the module propagation of
Friedland/Workstreams/RECT-H3/2026-12-15/residue-module-induction-and-fourier-high-normal/MODULES.md. Write \(Z=vm+1\), \(\eta=a-2\). A large module has \(Z-v\) target coordinates and \(v\) functions on them summing to the indicator of the module. Its targets are outside the selected mark list. With \(\ell\) Gale rows and \(z_\ell=\lfloor\ell Z/v\rfloor\) selected labels, the required local independence is exactly the rank of the columns
\[
 G_i\otimes\left(e_s,\left(K_{ij}T_{js}\right)_{j=1}^{Z-v}\right),
 \quad K_{ij}=\frac{w_j-w_i}{\tau_i-\tau_j},
 \qquad 1\le i\le z_\ell,\ 1\le s\le v.
\]
The target matrix \(T\) has row sums one, and \(\tau\) for marks and target nodes are distinct. These are the actual \(R,Q\) coordinates of the graph, not independent random normal planes.

## Analytic seeds \(m=2\), with every \(v\)

There are \(v+1\) target coordinates. Take \(T_{s,-}=e_s^t\) for the first \(v\) targets (pure targets), and give the last target column weights \(T_{*,s}=1/v\).

If \(\ell<v\) then \(z_\ell=2\ell\). Choose the Gale columns in pairs \(e_g,e_g\), \(1\le g\le\ell\). For each \(s\), each pair is killed by one constant row and the corresponding pure target Cauchy row, whose two coefficients are generically distinct. The last mixed target is not needed. This proves full column rank.

If \(\ell=v\) then \(z_\ell=2v+1\). Take \(v\) pairs of Gale columns \(e_g,e_g\), and the final column all ones. Write their distinct marked nodes as \((\alpha_g,A_g),(\beta_g,B_g)\) and \((\gamma,C)\) in the affine \((\tau,w)\)-plane. Choose all pair lines distinct and the final mark off every pair line. At a pure target point \((t_s,w_s)\), put
\[
 d_{1g}=\frac{w_s-A_g}{\alpha_g-t_s},\qquad
 d_{2g}=\frac{w_s-B_g}{\beta_g-t_s},\qquad
 d_0=\frac{w_s-C}{\gamma-t_s}.
\]
In coordinate \(s\), after the constant and pure-target rows, the surviving coefficients are expressed by the scalar coefficient \(u_{0s}\) on the last shared marked column: the pair entries are
\[
 u_{1g}=\frac{d_{2g}-d_0}{d_{1g}-d_{2g}}u_{0s},\quad
 u_{2g}=-u_{0s}-u_{1g}.
\]
This follows by solving two equations per pair, with determinant \(d_{1g}-d_{2g}\). The mixed target has fixed generic \((t_*,w_*)\) outside all pair lines. Its coefficient on \(u_{0s}\) in Gale row \(g\), up to the nonzero \(1/v\), is
\[
 (d_{1g}^*-d_{2g}^*)\frac{d_{2g}-d_0}{d_{1g}-d_{2g}}+d_0^*-d_{2g}^* .
\]
Here stars evaluate at the mixed target. Choose each pure point \(s\) on pair line \(s\) in a limit, avoiding other lines, intersections with the line from its pair to the last mark, and coincident \(\tau\)'s; perturb just its \(w_s\) by a common small \(\epsilon\). Then only \(d_{1s}-d_{2s}\) tends to zero in its column, with a simple zero, while \(d_{2s}-d_0\) stays nonzero. Also \(d_{1s}^*-d_{2s}^*\ne0\). Multiply each column of the mixed residual matrix by \(\epsilon\); its limit is diagonal with nonzero entries. The full mixed residual matrix is therefore nonsingular at some actual nonzero \(\epsilon\); the pure equations there are legitimate eliminations. This proves the analytic seed. The functions \(T_j\) are independent since the pure indices are a basis.

For \(m\to m+1\), add \(v\) target coordinates with standard-basis \(T\)-rows and \(\ell\) selected marks with coordinate Gale columns. Put them in one new small cluster at a distinct node, with all offsets distinct and target \(w=1\), mark \(w=0\). Append these \(v\ell\) rows to an old nonzero minor and all new columns. Scaling the new rows by the cluster size gives a vanishing old-column block and a new-column block diagonal with nonzero Cauchy entries; the old-row, new-column block stays finite. This is the rank propagation of MODULES, independent of any finite seed check. Its opens give independent columns for every subset selected.

## Small-module reserve for every quotient height

Set \(t=\max\{2\eta,m\}\le\eta m\). Then \(n\ge t\), \(b=(Z-v)n-\eta\), and \(b-d\ge n-\eta\ge\eta\). Thus the genuine multiple-cut chart uses \(u=a-3=\eta-1\), with function dimension \(d+\eta\), so no extra graph coordinates. Use \(n-t\) analytic large modules as above and \(g=tv+\eta\) small modules with one indicator each. Their total size is \(tZ-g\), between \(g\) and \((m-1)g\) by \(t\ge2\eta\) and \(t\le\eta m\). Distribute them with individual sizes \(1\le b_j\le m-1\); all \(z_\ell\le vm+1\le g\) selected label coordinates lie in distinct small modules. The total dimensions are correct:
\[
 (n-t)(Z-v)+(tZ-g)=b,\qquad (n-t)v+g=vn+\eta.
\]

For a subset of \(x\) selected labels including \(q_j\in\{0,1\}\) labels in module \(j\), each large module gives \(vx\) independent dimensions. The small module gives at least \(\min(x-q_j,\ell(b_j+1))\), the Cauchy-plus-constant test of MODULES, by specialization witnessing every relevant open. Put \(C_j=\ell(b_j+1)\le\ell m\). If \(x\le\ell m\), the sum over small modules is at least
\[
 \sum_j\min(x,C_j)-x\ \ge\frac{x}{\ell m}\sum_j C_j-x
 =t v x +(t/m-1)x\ge t v x .
\]
The only remaining size is \(x=\ell m+1\) when \(\ell=v\). Then each \(x-q_j\ge\ell m\), so all capacities are saturated and the rank is \(\sum_j C_j=\ell t Z=t v x\). Thus every subset of chosen enlarged planes meets the Hall--Rado bound \(dx\). Independent cuts of actual \(d\)-planes in them give the literal \(\ell\)-row Gale injection, not an assertion of arbitrary normals in the ambient space.

Finally write \(h=r-c\), group its rows in packets of \(v\) and one smaller packet, and use the above capacities \(z_\ell\). Their total capacity is \(\lfloor hZ/v\rfloor=\lfloor hE/d\rfloor\ge r\) by the actual critical budget. Assign at least the packet row count and at most its capacity labels in each, possible as \(r\ge h\); restrict the local theorem to the selected subsets and intersect with the open of full row rank of the coefficient block. Each packet property is a nonempty open on the same unrestricted actual radial factor space by the prior chart, hence all can hold simultaneously. This gives actual Gale injectivity, equivalent to full critical tangent rank. A nonzero full ordinary minor has degree at most \(2abc\), giving the original grid by coordinatewise interpolation.

**O.** The proof specifically takes numerator \(q=1\) in reduced \(E/d=m+q/v\), and requires \(n\ge\max\{2(a-2),m\}\). It does not address all residue gaps or the endpoint \(d=b-1\) at largest \(c\). No finite-field seed is needed here.
