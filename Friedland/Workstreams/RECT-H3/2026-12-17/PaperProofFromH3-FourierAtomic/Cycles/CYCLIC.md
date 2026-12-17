# Stationary Fourier: balanced periodic words, zero-solution proof, and the actual minor

This is the cyclic-elimination part of the fixed STATIONARY_FOURIER proof. It takes the explicitly realized column charts from the companion geometry part and proves that the homogeneous relation under those charts has only the zero solution. No assumption about independence of abstract contact spaces is made. The subsequent capacity calculation and the application to true stationary relations are separate.

## 1. Balanced floor-word visits, including wraparound

For integers \(m\ge1\), \(0\le n\le m\), let \(S(m,n)=\{\lfloor\ell m/n\rfloor:0\le\ell<n\}\) in \(\mathbb Z/m\) when \(n>0\), and let \(S(m,0)=\varnothing\). When \(n>0\), the floors with \(\ell\in\mathbb Z\) are distinct (step \(m/n\ge1\)), and increasing \(\ell\) by \(n\) adds \(m\). They are exactly the periodic inverse image of \(S(m,n)\) in \(\mathbb Z\). Therefore in any interval of \(N\ge0\) successive indices starting at any integer \(j\) the visit count is
\[
 \#\{\ell\in\mathbb Z: jn/m\le\ell<(j+N)n/m\}
   =\left\lceil(j+N)n/m\right\rceil-\left\lceil jn/m\right\rceil
   \le\left\lceil Nn/m\right\rceil .
\]
The final step follows from \(\lceil x+y\rceil\le\lceil x\rceil+\lceil y\rceil\), and the same formula is zero for \(n=0\). Projection to a cyclic orbit need not preserve distinct positions if the window is longer than a cycle; the formula counts visits with multiplicity, exactly as needed. In particular it remains valid across the chosen origin.

Use \(I=S(e,s)\), \(D=S(b,d)\) and \(d=\lfloor b(e-s)/e\rfloor\), for \(0<s<e\). On the permutation \(P(k,i)=(k+1,i+1)\) of \(\mathbb Z/e\times\mathbb Z/b\) mark sources \((k\in I,i\in D)\) and sinks \((k\notin I,i\notin D)\). At any position the value \(1_{\mathrm{source}}-1_{\mathrm{sink}}\) equals \(1_I+1_D-1\), not just an upper bound. For \(N\) successive positions its sum is at most
\[
  \lceil Ns/e\rceil+\lceil Nd/b\rceil-N\le1.
\]
Indeed \(s/e+d/b\le1\), and the sum of the two ceilings is an integer strictly below \(N+2\). Thus the inclusive forward segment from a source to the next source cannot avoid all sinks, since otherwise the difference would be at least two. If there is only one source on a cycle, include its second visit one full turn later; this uses the periodic counting formula, rather than counting a cut cycle as a linear list. Both endpoints are counted.

## 2. Exact Fourier reduction

Write \(\mathcal F=\mathbb C^e\), with coordinate basis \(E_\alpha\). Fix primitive roots \(\xi,\zeta\) of orders \(e,b\), respectively, and the Fourier basis \(\varphi_k=\sum_{\alpha=0}^{e-1}\xi^{\alpha k}E_\alpha\). The basis is invertible by Vandermonde on the distinct scalars \(\xi^\alpha\). Define \(T E_\alpha=\xi^\alpha E_\alpha\); then \(T\varphi_k=\varphi_{k+1}\) with cyclic indices. In column \(j\), set \(u_j=u\zeta^j\) and avoid \(u=0\) and the finitely many collisions \(1-u\zeta^j\xi^\alpha=0\).

The realized column chart used here is the following. After quotienting by the baseline radials, the ordinary groups can be pivoted off, with no effect on the surviving main and last coordinates of the main lists or on the image of \(w\). The base directions in those two coordinates are \(E_\alpha\otimes(1-u_j\xi^\alpha,1)\), up to nonzero separate factors. The extra directions are \(\varphi_k\otimes(1,w_k)\) for \(k\in I\), likewise up to nonzero factors. These statements concern the virtual enlarged list, whose missing own-slot directions are supplied only for this rank test. Each actual retained direction appears among its columns. The added radii \(w\otimes(\zeta^{ij})_j\), \(i\in D\), have main coordinate zero and last coordinate \(\beta_j\zeta^{ij}\) with \(\beta_j\ne0\). The factors \(\beta_j\) need not be equal.

The base pivot is precisely the invertible map \(1-u_jT\) on the main coordinate. Cancel it to reduce each extra direction to a last-coordinate vector; up to one common sign for each extra, the resulting vectors are
\[
    (1-u_jT)^{-1}\varphi_k - w_k\varphi_k .
\]
Dividing this equation by the nonzero \(\beta_j\) absorbs it into the extra coefficients without affecting those vectors' span. Thus, for a putative relation, choose \(a_i\in\mathcal F\) for the auxiliary copies of each added radial, and sequences \(z_k(j)\) with \(z_k=0\) for \(k\notin I\), so that \(v(j)=\sum_{i\in D}\zeta^{ij}a_i\) is obtained by the displayed residual vectors with these coefficients (one sign can be absorbed). Writing \(h(j)=(1-u_jT)^{-1}\sum_kz_k(j)\varphi_k\) gives exactly
\[
  h_k(j)=u\zeta^j h_{k-1}(j)+z_k(j),\qquad
  v_k(j)=h_k(j)-w_k z_k(j).
\]
Here \(w_k z_k\) means zero for \(k\notin I\), where \(w_k\) is not required to be defined. Invertibility ensures both directions of this reduction. Fourier expansion in \(j\) is invertible by the analogous Vandermonde on \(\zeta^i\), and multiplication by \(\zeta^j\) shifts the frequency forward by one. Thus at \((k,i)\) the scalar recursion is
\[
    \widehat h_{ki}=u\widehat h_{k-1,i-1}+\widehat z_{ki},
    \qquad
    \widehat v_{ki}=\widehat h_{ki}-w_k\widehat z_{ki};
    \qquad
    \widehat z_{ki}=0\ (k\notin I),\quad
    \widehat v_{ki}=0\ (i\notin D).
\]

## 3. Zero solution on every cycle

At a nonsource nonsink, the value of \(h\) is a nonzero multiple of the preceding value \(h_-\): the multiplier is \(u\) for \(k\notin I\) and \(u w_k/(w_k-1)\) for \(k\in I\). The latter follows by substituting \(z=h-u h_-\) into \(v=0\). It uses \(w_k\notin\{0,1\}\). At a sink the two equations give \(h=h_-=0\). At a source, the homogeneous equation does not constrain \(h\) directly.

If a cycle has a source, for each source in turn take the first sink before the next source; its existence is §1. The sink kills its predecessor, and invertible backwards propagation between them kills the starting source. Forward propagation from each now-zero source, resetting both values at any intervening sinks, kills all values. This includes a unique source and works when the first sink immediately follows that source.

If there is no source but there is a sink, forward sweep from it kills all values. If there is neither, the return equation at a point is \(h=\Lambda(u) h\) with \(\Lambda\) the product of all multipliers along that cycle. In the five-dimensional main construction the \(w_k\) are fixed independently of \(u\), so \(\Lambda(u)=C u^\ell\) with \(C\ne0\) and \(\ell>0\) the cycle length. In the four-dimensional main construction each \(w_k\) is the extra-owner parameter at a fixed chosen column \(j(k)\):
\[
 w_k=\frac{u\zeta^{j(k)}}{u\zeta^{j(k)}-\lambda_{j(k)}},
 \qquad \frac{w_k}{w_k-1}=\frac{u\zeta^{j(k)}}{\lambda_{j(k)}}.
\]
The \(\lambda_{j(k)}\) are fixed nonzero lifts. Thus the multiplier from a visit to \(I\) is a fixed nonzero constant times \(u^2\), and the return product is \(C u^{\ell+N_I}\) with \(N_I\) the visit count on that cycle. Its positive exponent is essential even when the roots of unity make the constant \(C\) equal to one. In either case the forbidden equations \(\Lambda(u)=1\) exclude only finitely many \(u\), which can be avoided together with the chart's finite exclusions. Then \(h=0\) also on such a cycle.

After inversion of the two Fourier changes, \(h=0\) implies \(z=v=0\); independence of the frequency basis gives all \(a_i=0\). Undoing the base pivot, and then the ordinary pivots, sets their coefficients to zero as well. The argument proves joint independence, including independence of the extra columns themselves, not only trivial intersection of their span with the additional radials.

If the arithmetic word parameter \(d=0\) is considered separately, take \(D=\varnothing\) without forming any floors divided by \(d\). Every cycle visits every \(k\) and hence a \(k\notin I\), so it has a sink, no source, and no frequency coefficient \(a_i\). In the actual stationary lemma, \(1\le e\le b\), \(0<s<e\) imply \(d\ge\lfloor b/e\rfloor\ge1\); no genuine case is lost by choosing either convention. If \(s=0\) the separate construction in §5 applies, including \(e=1\).

## 4. Retain the actual labels and pass to a literal nonzero minor

Writing \(t=qe+s\), the number of baseline plus additional radials in the enlarged witness is
\[
 (a-q-1)b+d
   =(a-q)b-\lceil bs/e\rceil
   =ab-\lceil tb/e\rceil\ge r
\]
because \(tb\le eE\) and \(E=ab-r\). The baseline kernel bases include every selected physical owner: at its own column it is a genuine radical coordinate vector, not one of the virtual arm directions. In \(\mathcal F\otimes(V\otimes W)\) the baseline radial copies are independent because different columns lie in direct summands and each baseline list is a basis. A putative joint relation among those baseline copies, the virtual enlarged arm list, and the additional radial copies projects to exactly the homogeneous quotient relation proved zero above. The remaining baseline coefficients then vanish independently.

Now remove all virtual arm columns, and remove enough excess unselected radials to leave exactly \(r\) true labels, preserving the selected \(t\). This takes a subset of independent columns, not a modification of the selected geometry. For a selected \(i\) whose second factor at the witness is the coordinate \(e_{j_i}\), its retained directions are the genuine \(z_i\otimes x_i\otimes e_j\), \(j\ne j_i\). Over arbitrary original mark variables, use this fixed deleted coordinate \(j_i\) and the nonempty chart \((y_i)_{j_i}\ne0\). Together with \(y_i\), those \(b-1\) coordinate vectors form a basis of \(W\) on that chart. The literal polynomial rank-test matrix has columns
\[
 f_\ell\otimes x_i\otimes y_i\ (i\le r,\ \ell\le e),
 \qquad
 z_i\otimes x_i\otimes e_j\ (i\le t,\ j\ne j_i),
\]
where \(f_\ell\) are the auxiliary basis coordinates. Its rank at the witness is \(er+t(b-1)\), so at least one maximal minor is a nonzero polynomial on the **original** common mark space. For a deterministic specification of a minor, fix admissible algebraic chart constants and perform elimination with u indeterminate over their algebraic number field. The positive return exponents above certify the required nonvanishing in that rational function field. Order the ambient rows and take the lexicographically first maximal row set with nonzero determinant, obtainable by exact elimination; choose the first positive integer u avoiding the finitely many chart poles, forbidden factors, and zeros of this particular minor. There is no claim that arbitrary row sets work, nor any need to keep the quotient chart itself as a parameter when evaluating that polynomial. This provides the nonempty actual-arm rank open, and proves the direct-sum property after taking the quotient by the \(er\) baseline-tensor copies of the retained genuine radial span. It is not a determinant proof that the *whole* three-arm map is onto; that requires the later stationary/contact argument.

## 5. The integral load \(s=0\)

Here \(t=qe\) and \(tb\le eE\) gives \(qb\le E\), hence \(r\le(a-q)b\). Partition the \(t\) selected labels into \(e\) groups of \(q\) and give each group a distinct auxiliary coordinate code. For a fixed group choose its first factors linearly independent; thus their uncoded pure arm spaces give the direct sum \(X\otimes W\) for the \(q\)-dimensional first span \(X\). The other \(r-q\) radial labels generically project independently to \((V/X)\otimes W\): this is a nonempty rank condition since \(r-q\le(a-q)b\), with a coordinate-product witness there. Therefore the intersection of the full radial span with \(X\otimes W\) is exactly the \(q\) selected radial lines of that group. Those lines are independent, again by the independent first factors and nonzero second factors. Each group has \(q(b-1)\) actual independent images in the common radial quotient. The conditions for finitely many individual groups are nonempty opens in the same irreducible space of mark factors; equivalently their nonzero polynomial tests can be multiplied. Auxiliary codes for distinct groups lie in direct coordinate summands, so the witness has all \(t(b-1)\) directions independent, with no Fourier frequency \(D\) needed. Choose any nonzero second-coordinate pivot per selected mark to express a literal rank-test matrix as in §4.

**Scope.** These proofs do not use a dimension count as a substitute for actual arm independence. They give the balanced-word, Fourier and literal rank handoff for the large and short code-batch constructions. Surjectivity of the physical column charts and dimension conditions for their simultaneous realization are the separate geometric inputs stated in §2; the repaired batch-capacity arithmetic and the contact projection are separate deductions. No Lean, checker, numerical rank sampling, GitHub change, or unrestricted H3 proof is claimed here.
