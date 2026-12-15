# Unbounded odd positive offsets E=2b+s with whole support-three transfers

**M.** Write \(n=a-2\ge5,\ L=n+b\), \(D_0=\lfloor(n-2)/2\rfloor\), let \(s\) be odd with \(1\le s<2D_0\), and put \(\kappa=(s+1)/2\). Suppose either
\[
 s\le D_0,\quad b\ge(7s+3)n,\quad\text{or}\quad b\ge8n^3.
\]
Then every strict format with critical deficit \(E=2b+s\) and
\[
                        2c\le nL-s-n\kappa                         \tag{L}
\]
has full actual rank and the original integer-grid witness. The admissible widths always include \(c=\lfloor(nL-s-n\kappa)/2\rfloor\), and the result uses arbitrary odd \(s\) in the stated growing interval. No fixed maximum for \(s\) is imposed. In particular the \(s=3\) case works for \(n\ge8,\ b\ge24n\) at the rounded upper edge of (L), so also covers \(n\ge9,b\ge50n\).

## Full transfer and exact graph

Take \(s\) special groups of size \(n-1\) (three-dimensional first supports), and \(N=b-s\) normal groups of size \(n\) (two-dimensional first supports), total \(r=nb-s\). Special groups have no outgoing arrows. For each special group demand
\[
 q=\max\left(0,\left\lceil\frac{3c-r-2(n-1)}{2n}\right\rceil\right)
\]
distinct normal sending groups. Let \(D=\max(q,\lceil sq/D_0\rceil)\). Fix \(D\) normal donors and distribute these demands by taking consecutive batches of \(q\) entries from their cyclic list. In each batch distinct donors occur since \(D\ge q\), and each donor serves at most \(D_0\) special receivers since \(\lceil sq/D\rceil\le D_0\). If \(q=0\), there are no donors and no special arrows.

A donor serving \(h\ge1\) special groups retains two stationary marks, uses two distinct pivots per special recipient, and has capacity \(n-2-2h\ge0\) for arrows to distinct other normal groups. Nondonor capacity is \(n-1\) and one stationary mark remains. The total normal capacity loss relative to \(N(n-1)\) is at most \(2sq+D\) (it is exactly \(2sq\) plus the number of donors used). Give each normal recipient \(d=n-1-\kappa\) distinct normal incoming groups, excluding itself. This graph exists if
\[
                        2sq+D\le N\kappa,\qquad N-D-1\ge d.       \tag{G}
\]
In fact for any \(k\)-subset of normal receivers with \(k\le n-1\), the \(N-D\) nondonors alone can offer at least \((N-D-1)k\) edges, since each can serve every receiver in the subset except possibly itself. For \(k\ge n\), the total capacity can be offered (even a source in the subset has \(k-1\ge n-1\) possible recipients), so suffices by (G). Integral bipartite max flow yields the graph. No independent choices of pivot movements are assumed after constructing the graph.

Apply the support-three whole-source lemma of the \(s=1\) paper: two stationary marks and two pivots routed to one three-dimensional support guarantee that the receiver kills all third marks of the source. The same source can send to any number of normal receivers with one pivot each and to several special ones with two each, since the two stationary marks serve every outgoing edge and all their pivots have zero first-jet value. To see the simultaneous step explicitly, the single extension \(G_g\) on the source must annihilate the two stationary first factors and their third factors. At any pivot \(i\to j\), the common value \(G_g(z_i)=F_j(z_i)\) is killed by the two stationary first marks and the pivot radial, and lies in a two- or three-dimensional receiving support. Generic independent projected marks force the value zero. Thus \(G_g\) vanishes on the entire source third span. At each such source third mark \(l\) not already killed as a receiving pivot, \(F_j(z_l)\) is killed by the receiver's one or two chosen pivot first marks, plus \(x_l\), again sufficient by genericity. Nondonors use the original one-stationary two-support mechanism. Each generic projected independence is certified on a nonempty open of the same factor space.

Consequently each special recipient kills \(n-1+nq\) actual third marks and each normal recipient kills \(n+nd=n(n-\kappa)\) third marks. Their remaining generic radial constraints imply zero conormals if \(3c-r\le2(n-1+nq)\) and \(2c-r\le n(n-\kappa)\), respectively. These follow from the definition of \(q\) and (L). In detail, after quotienting by the recipient's first marks and by the prescribed third spans the surviving pair products are generic in a product with first dimension 3 or 2, and the two inequalities give enough independent coordinate-product samples. If the killed third marks already span \(C\), there is nothing further to prove. Thus the genuine first derivative on the entire kernel is onto its initial cokernel, which yields a full-rank ordinary tangent minor and its integer-grid specialization as in the two-b proof.

## Numerical gates and admissibility

Using (L) in \(q\) gives \(q\le (b+3n)/4\); indeed before the ceiling the upper expression is \(b/4+3n/4-3\kappa/4-1+(4-s)/(4n)\). For \(s\le D_0\), \(D=q\), and \(2sq+D\le(2s+1)(b+3n)/4\). The bound \(b\ge(7s+3)n\) implies this is at most \((b-s)\kappa\), since \(4s\kappa=2s(s+1)\le sn\). For the second width gate put \(\alpha=\max(1,s/D_0)\le2-1/D_0\). Then \(D\le\alpha q+1\) and
\[
 2sq+D\le\left(\kappa-\frac{1}{4D_0}\right)b+3n\kappa+1
           \le (b-s)\kappa
\]
because \(b/(4D_0)\ge4n^2>(s+3n)\kappa+1\). In both cases \(N-D-1\ge b/2-s-3n/2-2\ge d\), proving (G).

For \(c=\lfloor(nL-s-n\kappa)/2\rfloor\), the gap \(nL-2c\) lies between \(n\kappa+s\) and \((n+2)\kappa\), since \(s=2\kappa-1\). The exact critical endpoints for \(r=nb-s\) are
\[
 \frac{s(n+2)L}{2b+s}\le nL-2c
 <\frac{(s+1)(n+2)L}{2b+s+1}=\frac{\kappa(n+2)L}{b+\kappa}.
\]
The right is strict since \(L=b+n>b+\kappa\). The left follows by multiplying out and using \(b\ge s(n+2)\): the difference between \((n\kappa+s)(2b+s)\) and \(s(n+2)L\) is at least \(n[b-s(n+2)]\). The chosen \(c\) satisfies \(b<c<(n+1)(b-1)\) by its two bounds \(nb\le2c\le nL\) and \(b\ge n+2\); and \(L<2b+s<2(L-1)\), so this is a strict negative layer with canonical index one. In all proofs the only finite enumerations are optional arithmetic checks; the graph and tangent ranks are analytic uniformly in the asserted parameters.
