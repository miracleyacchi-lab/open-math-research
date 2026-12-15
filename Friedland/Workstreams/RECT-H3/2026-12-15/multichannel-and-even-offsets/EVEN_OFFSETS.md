# Unbounded even offsets with special buses also donating

**M.** Let \(s\ge2\) be even, \(n=a-2\ge40s\), \(L=n+b\), and \(\kappa=s/2+1\). Assume
\[
             \left\lceil\frac{(3s+4)n}{4}\right\rceil
               \le b\le
             \left\lfloor\frac{(7s+8)n}{8}\right\rfloor .
\]
Then every strict admissible format with \(E=2b+s\) and
\[
                            2c\le nL-n\kappa-s-2                   \tag{L2}
\]
has actual full tangent rank with its integer-grid witness. In particular \(c=\lfloor(nL-n\kappa-s-2)/2\rfloor\) is always a strict critical width with \(r=nb-s\). The offset \(s\) is unbounded, and the allowed widths are quadratic in \(a\), not superquadratic or asymptotic. This is not a proof for every even offset or every \(c\).

## Reuse of the actual support-three transfer

Use \(s\) special buses of size \(n-1\) with three-dimensional first support and \(N=b-s\) normal buses of size \(n\) with two-dimensional first support. As in the support-three proof, choose
\[
 q=\max\left(0,\left\lceil\frac{3c-r-2(n-1)}{2n}\right\rceil\right)
\]
distinct normal donors, common for all \(s\) special recipients. Each such donor sends two pivots to each special recipient, using \(2s\) distinct marks in total, and retains two stationary marks. Their capacity toward distinct normal recipients is then \(n-2-2s\); other normal sources have capacity \(n-1\), retaining one stationary mark. All are nonnegative by \(n\ge40s\).

**The new step is to permit each special group to serve as a source toward normals**, using at most \(n-2\) pivots and leaving one stationary mark. A special bus's incoming and outgoing arrows share actual factor labels, but there is no new compatibility requirement: the true first jet has one unknown receiver conormal \(F_j\) and one source extension \(G_g\), with a relation between their restrictions along each used pivot as in (1) of the two-b proof. For an outgoing arrow from a special group the **receiving** support is two-dimensional, so a single stationary owner in the source suffices by the two-support whole-source lemma. The fact that the same source bus also receives from other groups does not change this implication. Likewise the two-stationary lemma forces whole-source vanishing for each incoming double pivot at a special recipient. All arrows are imposed at the same perturbation parameter.

Give every normal recipient exactly \(d=n-1-\kappa\) incoming groups, allowing either source size and excluding its own group. The graph below ensures at most two short sources per receiver. Each receiver therefore kills at least
\[
                 n+nd-2=n(n-\kappa)-2
\]
distinct actual third marks. The remaining radials kill the two-dimensional-support conormal because \(2c-r\le n(n-\kappa)-2\) by (L2). At a special receiver its own \(n-1\) labels and the \(q\) full-size donor groups give \(n-1+nq\) killed third marks, enough for the three-dimensional support because \(3c-r\le2(n-1+nq)\). As before, if the marks span \(C\) this needs no exterior radials; if not, generic quotient coordinate-product ranks suffice. These are simultaneous opens in the same irreducible factor space. The ordinary full tangent minor follows from the actual first-jet criterion, and interpolation gives the original grid.

## Exact Hall and format inequalities

The total normal incoming capacity from all buses is
\[
 N(n-1)-(2s+1)q+s(n-2).
\]
It is at least \(Nd\) if \((2s+1)q\le N\kappa+s(n-2)\). Let \(U=\max(0,(2s+1)q-N\kappa)\), the amount needed from the special sources. Then \(U\le s(n-2)\le2N\), the latter by \(sn\le2b\). Divide the \(U\) special-source demands into batches of two (and one final singleton if needed), on distinct normal receivers, and assign these requests by using the special sources cyclically. Each receiver gets at most two distinct special sources, and each source uses at most \(\lceil U/s\rceil\le n-2\) slots. If receiver \(j\) gets \(u_j\) such sources, its normal-source demand is \(d-u_j\ge0\). For a subset of \(k\le n-1\) normal receivers one may use only the \(N-q\) nondonor normal sources, giving capacity at least \((N-q-1)k\) since only their own self-edges are missing. This meets demand if \(N-q-1\ge d\). When \(k\ge n\), every normal source can deliver its full capacity to that subset, so the total remaining demand \(Nd-U\) is covered by the normal capacity. These Hall conditions give the remaining integral graph.

By (L2),
\[
 q\le (b+3n-3\kappa)/4-(s+2)/(4n).
\]
Indeed the ceiling before adding its at most one unit gives the same expression minus one. This upper expression is positive in the specified band even when \(q=0\). Four times the total capacity margin based on that upper bound is
\[
 3b-(2s+3)n+(2s+3)\kappa-8s+ (2s+1)(s+2)/n
 \ \ge\ sn/4-8s\ \ge0 .
\]
Also \(N-q-1\ge3b/4-3n/4-s-1\ge 9sn/16-s-1\ge d\) using \(s\ge2,\ n\ge40s\). Thus the exact graph and literal tangent proof apply.

For the explicitly selected \(c\), write \(g=nL-2c\), so \(n\kappa+s+2\le g\le n\kappa+s+3\). The exact critical interval for \(r=nb-s\) is
\[
               \frac{s(n+2)L}{2b+s}\le g
                      <\frac{(s+1)(n+2)L}{2b+s+1}.
\]
The left inequality follows by multiplying out, with margin at least \(2nb-sn(n+2)\ge0\), even using the weaker \(g\ge n\kappa+s\). For the strict endpoint, use \(g\le n\kappa+s+3\le n\kappa+2s+1\). It suffices to check
\[
 (s+1)[n^2+(2-\kappa)n-2s-1]>(n+2s)b.
\]
The bracket is at least \((39/40)n^2\) since \(n\ge40s,\ s\ge2\), while \(n+2s\le(21/20)n\), giving a threshold at least \((13/14)(s+1)n\). Our b is at most \((11/12)(s+1)n\). Thus the critical rank is exactly \(nb-s\). Finally \(nb\le2c\le nL\) in this parameter range and \(b\ge n+2\) ensure strict \(b<c<(n+1)(b-1)\); \(L<E<2(L-1)\) verifies canonical index one and negative budget. No finite extrapolation is used.
