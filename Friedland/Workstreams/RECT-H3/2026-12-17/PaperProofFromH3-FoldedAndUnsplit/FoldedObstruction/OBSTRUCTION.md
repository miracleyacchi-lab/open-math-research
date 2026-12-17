# FOLDED_CROSSES exact obstruction (c568c59)

Scope: §§3–4, conditional only on the fixed actual-contact flag (both supports) and the completed quotient-record dominance of §§2.2–2.3. No assumed independent full tangent planes. Use original \(D,U,Q,H,p_Z,m,w,j,g,k\), with \(u=L-w=m+j\).

## Shared-cell incidence

Fix actual generic selected marks, using the whole actual family before normalizing. If \(u\le b-k\), then for one chosen label the second projection of \(B_i\) modulo its own mark has dimension ≤\(u\). After taking the quotient by that projection and the mark, the other marks span a space of dimension ≥\(k-1\). Some \(k-1\) of them are independent; every fixed set of that size has the same generic minor rank by permutations fixing \(i\). This use of symmetry is on the common rank stratum, before selecting the coordinate frame. Impose all finitely many such open tests at once. If the \(k\) prequotient contact vectors add to zero modulo selected radials, project by the span of the selected second marks. Independence of the selected first factors forces each second velocity into the selected span; the independence just obtained forces them to vanish modulo their own marks. Then the independent selected second factors force the first velocities to vanish modulo their respective marks. Thus the \(B_i\) are in direct sum **in the domain**. A record reparametrization fixing each selected column acts by one automorphism of the joint domain, so preserves this directness and each individual domain.

In the space of maps from the joint domain to \(V\), with chosen \(B_i\) in direct sum, requiring their images in \(S\) costs \(ku p_Z\) independent linear equations. The parameter space adds at most \(H p_Z+ku(L-u)\). Thus dominance gives \(kug\le H p_Z\). This uses actual shared cells at their defined locations; the linear restrictions are independent only on the direct sum of the chosen \(B_i\), not on the full domains.

For \(u>b-k\), choose the \(p_Z\)-plane \(Z\) and inside it a \(g\)-plane at each label. Each unshared cell imposes \(g\) independent linear conditions on its image, and each shared cell imposes at least \(g\), since the span of its two \(g\)-planes has dimension ≥\(g\). Distinct cell values are independent coordinates of a general joint-domain map. The cell count, with \(k(k-1)\) distinct ordered cross cells, gives codimension at least \(kLg-k(k-1)g\). Stratification by the ranks of sums of the \(g\)-planes is allowed, and only lowers parameter dimension; their total parameter bound is \(H p_Z+kg(p_Z-g)\), which yields \(k(u-k+1)g\le H p_Z\). This does not presume the two annihilator spaces at shared cells are transverse.

## Exact scalar contradiction

Let \(\nu>0\) be the genuine defect, \(\sigma=rL-cE\ge0\). The earlier contact telescope bound (same fixed configuration) gives
\[
(c-w)H\le(r-w)m-\nu-\sigma,\qquad
(c-w)g\ge (r-E-D)w+(r-w)j+\nu\ge(Q-1)Dw>0.
\]
Indeed its upper bound on the contact tensor span is compared with \(gH+wm\); the \(wm\) subspace arises from \(w\) chosen \(F_i\)'s independently complementing every outside \(Z\cap K_j\), by symmetry and simultaneous rank opens as in CONTACT-TELESCOPE §5. In particular \(g>0\) is a proved consequence, not an added generic-rank hypothesis. Put \(x=c-w\). Since \(m\le L\) the slack term cancels the \(\sigma m/L\) in \(rm\); hence \(H/m\le(cQ-w)/x\). Also \(p_Z/g=1+w/g\le 1+x/((Q-1)D)\). Their product upper bound is
\[
 \mathcal B(x)=(1+(Q-1)c/x)(1+x/((Q-1)D)),\quad x\in[D,c].
\]
Its second derivative is \(2(Q-1)c/x^3>0\); its two endpoints are precisely \(C_1,C_0\). More exactly
\[
\mathcal B(x)-C_0=w((Q-1)/x-1/((Q-1)D)).
\]
Thus for \(Q\le2\) the global bound is \(C_0\). In the larger-contact branch \(u\ge b-k+1\), \(w\le W_0\) and \(u-k+1\ge b-2k+2>0\). By \(m\le u\) and the fact \(u/(u-k+1)\) decreases in \(u\), the second incidence gives \(k\le C_b\) using the displayed difference and \(c>W_0\).

For small contact the first incidence gives \(k\le H p_Z/(mg)\), hence \(\le\max(C_0,C_1)\) in the intermediate range. For \(Q\ge2+U\) we have \(E\le(k-1)b\le k(b-1)\), since \(k\le a\le b\); therefore \(K=\lceil E/(b-1)\rceil\le k\) and \(m\le b-k\) ensures the zero-loss telescope. In it \(H/m\le Q+w/D\), and \(p_Z/w\ge Q-m/D\ge Q-U+w/D\). Because \(Q-U\ge2\), \(s\mapsto s/(s-1)\) decreases throughout the range. For \(v=w/D\in[0,U]\) we get
\[
 k\le (Q+v)(Q-U+v)/(Q-1-U+v).
\]
This function equals a linear expression plus \((1+U)/(Q-1-U+v)\), and is convex. The value at \(v=U\) is \(C_0\); the value at \(v=0\) differs below \(C_0\) by
\(QU(Q-U-2)/[(Q-1)(Q-U-1)]\ge0\).
So the strict gate (3) excludes all contacts in both branches, including its \(Q=2\) and \(Q=2+U\) transitions.

Conclusion: §§1–4 give actual rank (and the fixed-mark interpolation consequence) under (1),(3), assuming the independently documented contact flag. The uniform parameter checks of §5, including its separate FULL_MULTIBATCH low-ratio construction, are not treated as proved by this document. No Lean or GitHub changes.

