# The two Plücker degrees of a positive actual-cut increment

**M.** Work in the non-contained Gale setting and notation of
[the previous actual-label cut](../local-cuts-and-symmetric-long-axis/CUT_GROWTH.md).
Set \(r=R_{\rm crit}\), \(n=r-v\), and
\(K=\min\{k\ge1:k(a+b-k)>r\}\). Assume \(1\le v\le w-1\) and
\(\tau_v>\tau_{v-1}\). Then some \(K\le k\le a-1\) satisfies one of:

1. \(n\le(k+1)v\).
2. There are nonnegative integer degrees \(d_A,d_B\) with
   \[
   \begin{aligned}
   d_A+d_B&\le kv,\\
   a d_A+k(a-k)&\ge (k-1)n+3,\\
   b d_B+k(b-k)&\ge (k-1)n+3,\\
   a d_A+b d_B+k(a+b-2k)&\ge(2k-1)n+3 .
   \end{aligned}
   \]
These are necessary conditions on an actual increase, not sufficient
conditions for a Gale obstruction. The inequalities do not assume independent
contact planes or general node parameters.

**Proof.** From the positive-increment argument in the cited paper, take a
nonzero homogeneous \(a\)-by-\(b\) matrix polynomial \(G\) of degree at most
\(v\), whose values at \(n\) distinct parameter points are nonzero forms in
the actual unselected \(P_i\). Homogenize to degree \(v\) if needed. The marked
ranks are all one and the same \(k\) (not necessarily the rank of \(F_i\)):
take a generic \(x\in T_v\) on the vector bundle used to construct the
rational family. Before denominators are cleared the value at label \(i\) is
the linear image \(x-\sum_j a_{ij}(x)F_j\); its generic rank is invariant
under unselected label permutations. Clearing denominators at these nodes
multiplies by a nonzero scalar. Hence \(K\le k\le a-1\) by the old rank gate
and separate singularity at each pair. If \(n>(k+1)v\), every
\((k+1)\)-minor is identically zero by its root count. The normal rank is then
exactly \(k\).

Take the saturated column and row image bundles over \(\mathbb P^1\); they
give maps to the \(k\)-plane Grassmannians of degrees \(d_A,d_B\). To see
the degree budget, the matrix of \(k\)-minors is rank one over the function
field. After taking the primitive homogeneous coordinate vectors of the two
Plücker maps, it is their outer product times a homogeneous scalar
polynomial. In fact any denominator of this scalar would divide every
entry of the product, whereas each of the two primitive coordinate lists
has gcd one. The minor entries have degree \(kv\), giving the first
inequality. There is no discrepancy between the saturated planes and
the ordinary images at the marked nodes, where a \(k\)-minor is nonzero.

The parameter count for a degree \(d\) family of \(k\)-planes in an
\(l\)-space is at most \(ld+k(l-k)\). Indeed the pulled-back tautological
subbundle splits as \(\oplus_j\mathcal O(-u_j)\) by the splitting theorem on
\(\mathbb P^1\), where \(u_j\ge0\) and \(\sum u_j=d\).
For a given splitting type its injective matrix of sections costs
\(l(d+k)\). Changing the source frame gives free orbits of dimension
\(h^0(\operatorname{End}(\oplus \mathcal O(-u_j)))\ge k^2\): a diagonal term
contributes one, and the two terms for each unordered pair contribute at
least two. There are finitely many splitting types for fixed \(d\).
This proves the count (compare [Strømme's dimension formula as used by Evain and
Sottile](https://franksottile.github.io/research/pdf/quot.pdf), with the
elementary count above sufficient here).

Normalize the first three labeled nodes to \(0,1,\infty\) by a projective
change of the parameter, leaving \(n-3\) parameters. For each node the first
mark must annihilate the prescribed column \(k\)-plane, a codimension \(k\)
condition. Projection to the first marks alone must dominate their
configuration space, so \(a d_A+k(a-k)+n-3\ge kn\).
The same reasoning on the second axis gives the third displayed inequality.
Retaining both marked factors for the same nodes charges the node
parameters only once and charges \(2k\) conditions per mark; it proves
the final inequality. If a finite union of choices of degrees and ranks
dominates, one of them dominates. This completes the proof.

## An explicit unbounded cut guarantee

For \(a\ge5,\ b\ge300a,\ L<E<2L-2\), and \(p<c\), the cut is lossless
for all \(0\le v\le \min(w-1,\lfloor7b/20\rfloor)\).
Indeed \(r=ab-E>(a-2)b-2a\), so \(n>(a-2-1/150-7/20)b\).
Also \(k\ge a-2\): ranks at most \(a-3\) have matrix locus dimension at
most \((a-3)(b+3)<r\) since \(b\ge300a\).
For every \(v\le7b/20\),
\[
 n>(a-2-1/150-7/20)b > a(7b/20)\ \ge (k+1)v
\]
(the middle inequality already holds at \(a=5\)).
Put \(\gamma=2+1/150+7/20\).
Then
\[
 (k-1)n-a k v>
 b\big[(k-1)(a-\gamma)-(7/20)ak\big]
 \ge b\big[(a-3)(a-\gamma)-(7/20)a(a-2)\big].
\]
The bracket increases in \(k\) for \(a\ge5\). The quadratic on the right is
at least \(11a/1500\) for all \(a\ge5\), by equality at \(5\) and the
positive, increasing derivative of the difference there. Thus
\((k-1)n-a k v> (11a/1500)b\ge(11/5)a^2>k(a-k)\).
This contradicts the first-axis inequality and \(d_A\le kv\).
The result is uniform in \(c\) in this deficit layer; it is a result about
the loss of a cut, not the full absence of non-contained obstructions.
