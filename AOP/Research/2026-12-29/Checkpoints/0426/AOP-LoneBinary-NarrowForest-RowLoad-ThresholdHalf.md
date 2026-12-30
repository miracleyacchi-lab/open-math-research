# Narrow forest row-load refinement: all interior denominator≥3

Immutable addendum to AOP-LoneBinary-EqualMacros-NarrowLast-PositiveResidue-Forest.md. It changes only a conservative one-sided reserve inequality in the actual nested forest coordinate witness, not the true physical transfer or terminal exterior rank. Under this refinement the narrow-aspect positive-residue threshold is high c_lim<1/2, rather than <1/4.

In AOP-LoneBinary-NestedEuclideanForest-ActualTerminalExteriorSpan.md Sections 1 and 4, the sufficient gate
  k+2C+1≤2b
ensures that in every reserved A row the low's k simple row increments and one actual high row-owner radial can be independent from the retained private x marks and selected companion y marks in that row. Its proof bounds their dimension by 2C because there are C common B columns. The literal actual needed bound is instead
  k+2D_row+1≤2b,
where D_row is the maximum number of occupied bank cells in any reserved A row over one local coordinate witness. Each used cell contributes at most its two-dimensional binary plane (whether only x or both x,y retained), and unused cells contribute zero. Different reserved row blocks are disjoint across highs, so D_row is a maximum within a single high. The actual pure-spanning k increments and row-owner addition proof is exactly the same using 2D_row instead of 2C. No other part of the actual column-owner Rado count depends on this k+2C bound: number forced column owners still ≤B_H per column and total≤B_H C; all those gates retain C unchanged.

For each high, its allocated forest edge bin of size t_e uses ceil(t_e/R0) distinct leaf columns, disjoint across its incident bins. Place its t_e cells in these columns and R0 reserved rows, distributed round-robin rows (or complete columns then partial last): each row receives at most ceil(t_e/R0) cells for that bin. For every terminal free label use its own distinct additional leaf column as in original proof, but distribute its one cell round-robin among R0 rows, so a row receives≤ceil(c_*/R0) additional free cells. All original edge-bin exact physical weights remain: a motion toward edge's endpoint sets 1 on its distinct column bin and 0 on all others; terminal motion uses independent coefficients on the distinct free leaves. No effect of row allocation (all row motion coefficients zero). All banks disjoint cells and terminal exterior witness unchanged. Consequently with a bounded number B of incident forest bins,
  D_row≤κ/R0+B+1≤S/R0+B+1,
  C≤S/R0+B+c_*.
These inequalities hold for every high in every local witness; the numbers of bins are fixed bounded for a finite strict limiting Euclidean sequence.

Now consider the narrow last-axis (2,d,n,n), d→∞, d=o(n), same exact arithmetic and near-saturation high rectangle replacement as preceding note. Let positive terminal high capacity limit c_lim=c_*/S<1/2. Choose fixed integer R0 sufficiently large that
  1/R0+c_lim<1/2, 1/R0<1/4.
Then C<(1−ε)n, and D_row<(1/2−ε')n for positive constants. All literal gates:
  R0+C≤h, C≤n−R, k≤n−R, k+2D_row+1≤2n,
  B_H≤2(n−R−k),
  B_H C≤2(n−R)n−k((n−R)+n),
and label count p≥P_H h+P_L k+P_Hκ+κ
hold eventually since k,h∼n, n−k∼d/2, R=B_H R0 fixed, p∼dn. The high complement witness uses generic full rectangle projection (h≥2(n−h)). All remaining actual forest arguments unchanged. Hence every irrational positive interior capacity ratio and every rational θ=p0/(p0+q0) in lowest terms with p0+q0≥3 is covered asymptotically; a finite strict Euclidean sequence reaches c_lim<1/2. The previously unresolved 1/3,2/3,1/4,3/4 are now included. Exactly θ=1/2 remains excluded from this positive strict criterion (lowest denominator2 and limiting high capacity1/2), as do θ=0,1 endpoints. No extension beyond actual same forest hypotheses.