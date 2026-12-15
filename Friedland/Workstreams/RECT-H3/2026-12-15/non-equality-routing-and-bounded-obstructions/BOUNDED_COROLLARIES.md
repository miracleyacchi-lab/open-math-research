# Two explicit consequences for bounded high-rank obstructions

These are independent short additions to the bounded-span route. They do not assert a complete classification of bounded matrix spaces.

## Extra gap below the diagonal threshold

Let \(S=a+b\), \(L=S-2\), \(k\ge4\) be the common slice rank, and suppose a generic bounded obstruction survives. Retain \(K=k(k+1)/2\), \(\lambda=(2k+1)/3\) and the ordinary bound \(B=K(S-\lambda)\) from [saturation](BOUNDED_SATURATION.md). In particular \(c<C_* = B/T_*-\lambda\), where \(T_*=(kab-B)/(L-\lambda)\). If \(a,b\ge k+1\) then with \(b'=S-k-1\) we have \(ab\ge(k+1)b'\), and hence
\[
T_*\ge K\,\frac{3b'-k-2}{3b'+k-4}.
\]
Put \(q=S-2k-3\). For every \(q\ge0\), substitute \(b'=k+2+q\) into this bound and simplify:
\[
                 L-c > \frac{2q(k-1)}{2k+3q+4}.
\]
The right side is nondecreasing in \(q\). For example \(c=L-1\) is excluded whenever \(q(2k-5)\ge2k+4\). This is a quantitative enlargement of the exclusion \(c\ge L\); it is only a necessary condition. The \(q=-1\) case was already handled by the exact [shadow gain](BOUNDED_GAIN.md).

## Alternating compression cannot be a generic obstruction

Suppose the span \(P\) has joint first and second supports of dimension \(k+1\) and is, after independent choices of bases on those supports, a subspace of alternating \((k+1)\)-by-\((k+1)\) matrices. This includes spaces that are proper subspaces of the alternating space. Assume \(k\ge3\). Each \(F_i\) has rank \(k\), so after identifying the two support duals by the common change of basis its left and right kernels are the same unique line. The projections of \(x_i,y_i\) to these support duals are nonzero at the general incidence point. Indeed zero projection at any generic label would hold at every label by permutation symmetry and then contradict the spanning marks. Thus the \(r\) pairs of projected marks must be matched by a single projectivity.

Choices of the two supports cost \((k+1)(S-2k-2)\) dimensions. The projectivity costs \((k+1)^2-1\). Once these are fixed, projective equality of the two nonzero projected directions costs \(k\) conditions on each of the independent actual pairs. This is the codimension of the graph of an isomorphism of projective \(k\)-spaces; the projection maps from the original factors are submersive off their kernels. The resulting incidence misses general pairs because
\[
 k r \ \ge\ k ab/3\ \ge\ (k+1)(a+b-k-1)\ >\ (k+1)(S-2k-2)+(k+1)^2-1 .
\]
For the middle inequality subtract the right side from \(kab/3\): it is nondecreasing in each of \(a,b\ge k+1\) for \(k\ge3\), and at \(a=b=k+1\) it equals \((k+1)^2(k/3-1)\ge0\). The first inequality follows from \(c\ge b\ge a\) and \(a+b+c-2\le3c\). This is a uniform exclusion at every \(p\), not just an incidence test at a fixed rank. It says nothing about a bounded space not simultaneously equivalent to such an alternating compression.
