# A uniform-indegree sufficient condition from the shared whole-source proof

**M.** In strict H3, set \(n=a-2\) and assume \(b<E\le2b\).
Write \(s=2b-E,\ e=b-s>0\), and
\[
 D=\max\bigl(0,\lceil(2c-r)/n\rceil-1\bigr).
\]
If \(D\le b-1\) and \(eD\le b(n-1)+s\), the actual critical tangent sum is full. This is not asserted to be necessary or to cover the whole first negative layer.

Use \(e\) receiver groups of size \(n\) and \(s\) groups of size \(n+1\), which are not receivers since their initial cokernels vanish as in [the proof](PROOF.md). The total number of labels is exactly \(nb+s=r\). Every group can send all but one of its owners to different receivers. We need a directed simple allocation with no loop and every receiver having indegree \(D\). For a set of \(k\) receivers, the sum of available source capacities into it is
\[
 \sum_g\min\{\,|J_g|-1,\ k-\mathbf 1_{g\ \mathrm{is\ in\ the\ set}}\,\}
 =\begin{cases}
      k(b-1), & k\le n-1,\\
      b(n-1)+s, & k\ge n .
    \end{cases}
\]
At \(k=n\), a possible missing self edge belongs to a size-\(n\) group and therefore still leaves its full \(n-1\) capacity. The two hypotheses give \(kD\) no larger than either branch. The max-flow min-cut theorem for the bipartite network with source capacities, unit permitted edges, and receiver demands \(D\) gives an integral allocation by these inequalities: for a fixed receiver subset, each source contributes the minimum of its capacity and its permitted-edge count into the subset. Choose one distinct moving owner per edge.

Each receiver then kills its own \(n\) third vectors and all third vectors of \(D\) distinct sending groups, at least \(N=n(1+D)\) labels. If \(c\le N\) this is sufficient by itself. Otherwise choose \(N\) of them including the owner group, and the remaining \(r-N\) genuine generic radial equations kill the residual \(2(c-N)\)-dimensional quotient because \(2c\le r+N\) by the choice of \(D\). The simultaneous Schur proof and integer bridge now apply unchanged.

For example (a,b,c)=(6,9,31) has r=39,E=15, n=4,s=3,e=6,D=5 and eD=b(n−1)+s=30, so the criterion is not restricted to the two stated exact layers.

An unbounded s=2 family: for even a≥6 and a≤b≤2a−2, take n=a−2 and 2c=nL+n+2. This is a strict shape: c>b, and twice the gap to (a−1)(b−1) is a(b−a)+a−2>0. With r=nb+2 and E=2b−2, the doubled strict lower and inclusive upper critical endpoints are nL+(n+2)L/(2b−1) and nL+(n+2)L/(b−1), respectively, which straddle the stated 2c since b−1<L<2b−1. One has D=n, and eD=(b−2)n≤b(n−1)+2 exactly when b≤2n+2. Thus this family is also full by the criterion.
