# Actual two-node factors for FIRST_1000 §6

Pin 26e3d507. Scope: LINEAR_NODAL §§1–2 and EFFECTIVE_FIRST_10000 §4, with the sharper sample term used in FIRST_1000 §6. Use strict long rectangular H3, hypothetical generic defect, and \(r>ab/2\). Put \(J=\lfloor r/(2c)\rfloor,\ N=a+J-1\). Then \(J<a/2\) since \(r/c<a\) (from \(r=ab-E<ab<ac\)), and \(2J\le N+1\). Interpolation on \(2J\) distinct nodes gives \(J\) independent equal-value conditions for pairs of nodes on degree \(\le N\), hence an \(a\)-space containing 1.

On the generic rank stratum the nonzero projectivized conormal incidence with common marked first-slice rank bound \(z\) projects dominantly. The rank bound is by minors and equations literally annihilate the three arms, so its projective closure projects onto the **whole** marked base, including the first marks given by evaluation vectors of a basis of that \(a\)-space. The conormal tensor then produces a nonzero polynomial matrix \(M\) with pairwise equal node values and, at sample parameters \(t_i\) distinct from the nodes and each other,
\[
 M(t_i)z_i=0,\quad y_i^tM(t_i)=0,\quad
 y_i^tM'(t_i)z_i=0,\quad \operatorname{rank}M(t_i)\le z.
\]
Nonzero follows by coefficient independence of the chosen polynomial basis; the derivative test is a true first-arm equation with velocity \(x'(t_i)\). At actual generic marks \(J_i\subseteq B_i\) kills the first-slice form paired with arbitrary third vectors on pure second directions; equivalently the restriction of \(T(-,-,z')\) to \(J_i\) vanishes for every \(z'\). Restriction to the second part of the pair directions has rank \(z\) (the marked second factor is already in its kernel), so \(m\le L-z\).

Let \(k>0\) be rational rank. Inside the rational column span take the polynomial submodule satisfying all \(y_i^t p(t_i)=0\). It is finite free of rank \(k\) by the PID theorem (contains the columns of \(M\)); starting from any basis reduce the sum of degrees by a unimodular leading-cancellation operation whenever leading coefficients are dependent. Pick a highest-degree member of a dependence and subtract aligned powers of the other columns. Thus one obtains \(M=UV\), \(\deg U_j=d_j\), \(\deg V_{j,*}\le N-d_j\), since a combination of reduced basis vectors has degree exactly the maximal shifted column degree. The rows of \(V\) are nonzero. Away from the samples a nontrivial kernel of \(U(\xi)\) could be divided by \(t-\xi\) to get a module member with a non-polynomial coordinate vector; impossible. Likewise \(M(t)z_i/(t-t_i)\) is a module member: at \(t_i\) use the derivative constraint, elsewhere use the unaltered left constraints. Its coordinates are \(V(t)z_i/(t-t_i)\), proving \(V(t_i)z_i=0\) even at exceptional rank drops.

For any fixed degree \(d\), the generic sample linear conditions on a \(b\)-vector polynomial have rank \(\min(r,b(d+1))\), by allocating coordinate test labels among the \(b\) directions and using Vandermonde minors. Use the transpose argument for \(c\)-vector polynomials. Only finitely many \(d\le N\) arise, so the nonempty opens coexist. Thus \(d_j\ge\lfloor r/b\rfloor\) and \(N-d_j\ge\lfloor r/c\rfloor\); since \(b<c\), *both* allowances are at least \(2J\). All node evaluations are independently free parameters before sample constraints. With \(r=qb+t,\ 0\le t<b,\ u=b-k,\ e=\sum d_j\), at most \(b-t\) independent basis columns have degree \(q\), giving
\[
 e\ge kq+\max(0,t-u)\ge k r/b-u,\qquad e>k(r/b-1).
\]

For clarity the exact sample loss here is \(Nk\), not \(2Nk\). Pick a nonzero \(k\)-minor of \(M\); it factors as the matching \(k\)-row minor of \(U\) times \(k\)-column minor of \(V\). Its degree is at most \(Nk\) and its vanishing order at each sample is at least
\((k-\operatorname{rank}U(t_i))+(k-\operatorname{rank}V(t_i))\)
by constant row operations in the two minors. Thus the joint \(y_i,z_i\) kernel constraints cost at least \(2kr-Nk\). The same minor of \(M\) also gives \(k-z\le Nk/r<3\). At a node pair where the common product rank is \(k-l\), \(U\) is full rank, two \(V\) rank conditions cost \(2l(c-k+l)\), and equality of products costs \((k-l)(b+c-k+l)\), using surjectivity with equidimensional fibres of multiplication on those rank strata (GL-transitivity on target). Distinct-node evaluation surjectivity makes these costs add. Their sum at each pair is \(k(b+c-k)+l(c-b)+l^2\ge k(b+c-k)\).

The ambient factor dimension is \(k(ac+Jc+b)-(c-b)e\). Ordered degrees admit the invertible polynomial basis gauge with \(\deg P_{ij}\le d_j-d_i\), negative allowances meaning zero and diagonal equal-degree blocks invertible constants. The product bound and inverse bound follow by triangular multiplication; the leading coefficient change is block triangular with invertible diagonal blocks, so reduced column degrees are preserved. The gauge acts freely and costs \(\sum_{ij}(d_j-d_i+1)_+\ge k^2\). Scalar product multiples add a further free dimension independent of the gauge (gauge fixes \(M\)). The sample dimension count is in the joint incidence, *after fixing factors* for the sample codimension lower bound. Fix the distinct sample parameters; only \(y_i,z_i\) vary. Among finitely many degree and rank strata, at least one dominates those generic sample data, with fibre dimension at least \(k^2+1\). Putting costs together gives
\[
 (J-1)u<ac-2r-(c-b)e/k+N
 \le(a-2)r/b+(c-b)(r/b-e/k)+N .
\]
The second inequality is the identity \(ac-2r=(a-2)r/b+(c-b)r/b-\sigma/b\) with \(\sigma\ge0\). This is the precise stronger input of FIRST_1000; no reliance on a subsequential limiting ratio is needed.

Remaining inputs: genuine generic defect and contact flag, and the scalar aspect reductions used to turn the last inequality into bounds for \(u,m\); they are logically separate. No Lean or repository writes.

