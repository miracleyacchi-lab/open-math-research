# Moving slack lines: reverse incidence removes arbitrary overflow for L ≡ 1 mod Y

**M.** In strict H3 take \(E=2L+Y\) with \(Y\ge3\), \(L=Yu+1\), \(u\ge5\), and \(a\ge Y+4,\ b\ge8,\ L\ge2Y+8\). Write \(K=r-2c>0,\ P=c-K\), and \(k_*=\lceil P/K\rceil\). Assume \(P\ge2K\) and the established internal-bin area gates
\[
     (a-3)(b-3)\ge 2k_*+3,\qquad (a-2)(b-5)\ge2k_*.
\]
If \(c\le Ku\) use the safe theorem. If \(c>Ku\), the construction below removes the genuine rounding overflow. Thus all corresponding \(c\) under these displayed geometric/box hypotheses give full actual tangent rank. \(Y\) is unbounded. This does not treat \(L\bmod Y\) other than one in the overflowing branch.

## Residue arithmetic and local reverse ranks

Write \(c=Ku+j\). Since \(KL-cY=\sigma\ge0\), \(jY\le K\). Balance the \(P=K(u-1)+j\) pairs into \(j\) large bins of size \(u\) and \(K-j\) small bins of size \(u-1\). Use the genuine internal predecessor cycles, external/other bins disjoint as before. Ordinary pair-source directions account for the two real predecessor crosses per recipient; quotient their independent images, leaving each pair residual conormal dimension \(Y\). Each triple's true derivative domain \(H\) has dimension \(L-Y\).

For the small bins the safe reverse theorem gives transfer onto the target sum of dimension \(Y(u-1)=L-Y-1\), with one slack line. For large bins the residual target sum has dimension \(Yu=L-1\). The same inverse rank test as in the odd \(Y=2\) coupling yields exact cokernel dimension \(Y-1\): choose total \(L-1\) sections, integral curve by the weighted forced strata and final ordinary-gradient Bertini (all proper forced strata finite where needed), and the triple extension has dimension at most \(r-3+(Y-1)\) before fixed radials. After the \(f-3\) fixed exterior and \(r-f\) common free radial equations, extension dimension is at most \(Y-1\), using stationary restriction independence as always. The dimension lower bound gives equality. Both moving sides of these balanced bins have at least three available columns because \(Y\ge3\) and their bin sizes are at least four.

## A universal moving pencil at every small target

Fix a balanced routing of the small bin's targets to its two moving pivots, at least two targets on each side, and choose one target \(i\). Keep all other routes fixed; at \(i\) allow its two weights to vary as an arbitrary \([\lambda_1:\lambda_2]\in\mathbb P^1\). For generic actual pair data the whole small transfer is onto **for every such pencil parameter**, not merely at separately generic choices.

Indeed choose the ordinary \(Y\) sections in each small target system and their integral common section \(X\) as in the multiplicity reverse proof. At **both** moving pivots all chosen sections have independent restrictions (Hall–Rado with \(Y\)-fold spaces and total \(L-Y-1\)); the same holds at the stationary pivot. Hence for any pencil ratio all prescribed restrictions can vanish only when every scalar coefficient vanishes, since the varied target has at least one nonzero weight. The six compatibility equations retain rank six using only the fixed other targets: removing the varied target leaves at least one full \(Y\ge3\) target on each moving side. Thus before free radials the dimension of admissible extensions for any parameter is at most \(r-f-1\) (subtract the six compatibility rows at total section count \(L-Y-1\), then the fixed exterior radial rows in the homogeneous triple annihilator). It intersects \(D\) trivially by stationary independence. Over the one-dimensional pencil parameter space the projective extension incidence therefore has dimension at most \(r-f-1\), as one subtracts projectivization and adds the parameter dimension. The chosen \(r-f\) general free points on \(X\) kill **all** these extensions: for fixed projective nonzero \(G\) its evaluation is not the zero section on \(X\), using the exact span \(D^\perp\); each independent free point imposes one scalar. The full incidence is nondominant. Intersect with the usual exact-rank radial and receiver tests. A rank-drop for some projective pencil parameter is closed on the actual generic raw charts by proper projection over \(\mathbb P^1\). This proves a genuine nonempty open with universal surjectivity. The finitely many choices of varied target \(i\) have simultaneous opens on the common actual pair construction.

Let \(H_{-i}\) be the common kernel of the other (fixed) target maps. It has dimension \(Y+1\), since the base transfer is onto. On it the varied target is an everywhere-surjective homogeneous pencil
\[
                 H_{-i}\otimes\mathcal O\longrightarrow D_i^*\otimes\mathcal O(1)
                           \quad\text{over }\mathbb P^1 .
\]
Its kernel fibers span \(H_{-i}\). In fact any constant functional annihilating all kernel fibers would be a global section in the image of the dual subbundle \(D_i\otimes\mathcal O(-1)\), hence zero. This uses the dual exact sequence of vector bundles, valid by everywhere surjectivity, and \(H^0(\mathbb P^1,\mathcal O(-1))=0\).

The sum of the \(H_{-i}\)'s is the entire \(H\), by the base full transfer: their quotient images are the distinct individual target components, and each contains the base kernel. Consequently the small bin's true slack lines obtained by varying one marked target at a time span the entire true triple domain \(H\). No density or arbitrary Grassmann-position of its slack line is asserted.

## One external target can see all of a triple's domain

Fix any disjoint external pair receiver \(T\) and its distinct predecessor, together with the small bin's triple. The actual map
\[
                 H\longrightarrow D_T^*
\]
given by placing an extra unit weight at one chosen triple pivot is surjective on a nonempty open of actual factors. This is the single-target reverse test on seven fixed marks: take \(Y\) generic sections in \(S_T\), with common integral complete intersection (singleton base codimension loss \(a-2-Y\ge2\)); independently prescribe their restrictions at the moving and either stationary pivot. Discard six compatibility ranks entirely: the triple extension dimension is at most \(ab-(3L-3)+Y\le r-3\) since \(L\ge2Y+6\). Subtract the fixed exterior radials and use the \(r-7\) common free radial marks on that integral section to kill every remaining extension. Exact \(D_T\) and stationary independence are as before. This gives the claimed actual map rank, irrespective of the original lower routing. Other lower target groups not used in this witness impose no extra restrictions on it, and all requisite rank opens over the common raw actual data coexist.

## Match and eliminate all overflow

Assign \(Y-1\) distinct small bins to each large bin, possible since \(jY\le K\). Use generic common data with all universal pencil and one-external-target properties, and fix the large-bin allocations. For a large bin let \(\Phi\) be its actual \(Y-1\)-dimensional cokernel conormal. Successively choose one response from each assigned small bin whose span in \(\Phi^*\) grows by one. If the previous span is proper, take nonzero \(\phi\in\Phi\) annihilating it, and a target \(T\) at which its component is nonzero. By the single-pivot external test this component defines a nonzero functional on the assigned small triple's \(H\). Since that small bin's available slack lines span \(H\), vary its own pencil to choose a slack line with nonzero functional. An extra actual coefficient from the indicated small pivot to \(T\) now yields the desired response outside the previous span. This changes only that small bin's own transfer and its one assigned outgoing slot; other small bins and the large-bin cokernel are unchanged. Thus after all choices the cross responses surject onto every large cokernel independently.

Finally scale the new outgoing coefficients by a common scalar, and use the determinant expansion in diagonal kernel/cokernel coordinates. The actual projected derivative is onto at finite parameter. The original genuine perturbation gives full ordinary tangent rank, so the established integer-grid bridge applies. This uses only rank-one slack and does not purport to solve higher remainder \(v=L\bmod Y\ge2\).
