# Actual multichannel transfer in higher Fourier strips (M)

This extends the affine two-block incidence of
gale-all-width-center-20261215.md beyond \(k=1\). It is a useful
quadratic-width region, not a complete H3 proof.

Use strict H3, \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ d=E-L\).
Assume
\[
\begin{gathered}
 k\ge2,\quad a\ge4k+8,\quad 1-k\le\eta\le a-2k-4,\quad
 d=k(b-1)-\eta,\\
 g=a-2k-3-\eta\ge1,\quad
 b\ge100 a^2\max(1,k/g).
\end{gathered}
\]
Then the actual critical tangent span is full for every corresponding
\(c\), with no congruence or slack restriction. In particular \(b\ge100a^2\)
suffices when \(g\ge k\). Write \(q=k+\eta\), \(G=g+q=a-k-3\),
\(\alpha=k(a-1)+\eta=(k+1)L-E\), \(\sigma=rL-cE\) and
\(T=(k+1)c-r\).

## Arithmetic layout

Set \(x=\alpha/(k+1)\), \(p=\lfloor x/4\rfloor\).
From \(\alpha\ge k(a-2)+1\) and \(\alpha\le(k+1)(a-3)\) we have
\(x\ge8,\ p\ge k,\ x/8\le p,\ p+1\le 3x/8\).
Strict criticality gives
\[
 T+1>(r-1)(\alpha-1)/(E+1)\ge a(a-2)/6>p^2
\]
using \(r-1\ge(a-k-2)b\ge ab/2,\ E+1\le(k+2)b\) and
\(\alpha-1\ge k(a-2)\). Partition \(T\) into parts \(e\in\{p,p+1\}\)
by taking \(\lfloor T/p\rfloor\) parts equal to \(p\) and raising the
required remainder by one. For each part take \(u=\lfloor Le/\alpha\rfloor\)
or \(\lceil Le/\alpha\rceil\), \(n=(k+1)u-e,\ h=n-u\).
Take floors first and raise enough to make \(\sum u=c\), or raise all
and add plain \(e=0,\ u=1\) blocks. This is possible since
\(LT=\alpha c-\sigma\). The total \(n\) and \(h\) are \(r\) and \(r-c\).
The actual local domain surplus is \(nd-hE=Le-\alpha u\), so each
lower surplus \(s\) and upper deficit \(\chi\) lie in \([1,\alpha-1]\).
If any strict lower remains then no plain blocks occur, and total upper
deficit minus total lower excess is \(\sigma\).
For any positive block
\[
 u\ge u_0:= b/[8(k+1)]-1,\qquad
 n\le 3E/[8(k+1)]+(k+1)\le 3b/8+a.
\]
Thus any two such blocks and one further marker fit among the \(b\)
distinguished labels, \(b-n\ge G\), and \(u_0\ge50a-1\).
In particular \(u>e\) and \(h'-g\ge u_0\) for every positive upper block
(since \(h'=k u'-e'\), \(e'\le 3x/8<a/2\)). Also
\[
 g u_0\ge \frac{100 k a^2}{8(k+1)}-g>2\alpha .
\]

## Actual noncolliding local chart

Use MODEL.md and LOCAL_INCIDENCE.md of
exact-fourier-incidence-and-quadratic-rounding (read from main
7fe6a581168a37a7a54b99521214dc6bac3c16d7). For the two disjoint
label blocks the \(k+1\) indicator groups each own \(u\) marks except
the last which owns \(u-e\), and it has a common additional unused
marker \(y_o\) with all \(Y_l=y_o\). Prescribe their nodes and independent
scales as there. Crucially **choose a genuine small nonzero node
perturbation** first, not the potentially colliding limit. In the
normalized variables the free vertical column starts with dimension
\(e\) outside, \(e-k\) owned. Its top coordinate
\(Q_{k+1,j}\) at the cyclic limit is a nonvanishing-node monomial times
\(S_j\). By LOCAL_INCIDENCE (16) and rank openness, the following
evaluation bounds hold for all subsets simultaneously after a small
generic perturbation to distinct powers:
* Outside columns lose \(\min(e,z)\) dimensions on \(z\) specified nodes.
* An owned column loses at least
\(\min(e-k,z-\mathbf1_{\{j\in Z\}})\) on a specified \(z\)-set \(Z\)
for \(z\le e\); for \(z>e\) use a subset of \(e\) nodes.
* On any \(e\) nodes all the column variables are determined by those
evaluations, so nonzero vertical tuple has common zero set \(Z\) of
size \(z<e\).
Indeed the limiting dimensions follow from (16), and at \(z=e\)
they follow already from ordinary polynomial interpolation. For every
specified node subset, ranks on the generic nearby chart can only
increase. This reasoning does not identify any actual block kernel at
colliding roots with the derivative-normalized kernel.

The reduced graph map has variables \(be-kn+e\) (last \(e\) from
\(R_B\)) and \(qn+gh\) tests; their difference is \(Le-\alpha u\).
The free coordinates of \(W\) are the \(k+1\) group components of
\(R\), \(Q_1,\ldots,Q_{k+1}\), and \(g\) ordinary scalars \(c_l\).
On an individual label the normalized vertical secant equations
leave \(k(b-1)\) coordinates, with \(Q_{k+1,j}\) free off the own
column (the \(Q_1\) coefficient is 1). The own \(R\)-zero leaves \(k\)
rather than one additional dimensions. Thus the actual individual
normal dimension is
\[
             k(b-1)+k-q=k(b-1)-\eta=d .
\]
The \(q\) mixed conditions are independent by their free coefficients
on all off-own \(Q_{k+1,j}\) (\(q\le b-1\)); the ordinary scalars are
then determined. This count uses pointwise normals, not blockwise
polynomial \(R\)-coordinates (where only \(R_B\) remains).
Own-coordinate adjustments enforce \(\beta\) independently in every
multiplier vector and are invisible on the vanishing own column.

## Rank and transfer incidences

For a nonzero lower candidate, \(Q_{k+1}\) cannot vanish identically:
otherwise every \(S_j=0\) by the full evaluation rank, then \(R_B=0\)
by a mixed row. Its common zero set \(Z\) of size \(z<e\) cuts at least
\((b-n)z\) dimensions just at outside columns. On fixed candidate
the mixed conditions cost \(q(n-z)\) (or are inconsistent), and
each ordinary row costs \(h\). Its projective overhead is therefore
at most
\[
                 s-1-(b-n-q)z .
\]
The same applies to all blocks with signed surplus in place of \(s\):
generic lower kernel has its exact surplus dimension, and balanced and
upper blocks are injective. After conditioning, ordinary coordinate
lists are independently free in \(U_Z\), of dimension \(u-z\), all
non-ordinary lower lists being fixed by the candidate.

An upper dual candidate \(\theta\) lies in the sum of the annihilator
of the diagonal \(R'_B\)-space in the mixed tests and the ordinary
\(g\times h'\) quotient dual. If its ordinary part is nonzero, its
union support has at least \(u'+1\) labels, since each ordinary row
is dual to a degree-\(<u'\) code. Killing every vertical-column test
therefore costs exactly \(be'-kn'\) independent multiplier
conditions, by the full evaluation rank on any \(e'\) labels.
A nonzero mixed-only dual supported on \(z'<e'\) costs at least
\((b-n')z'\) just at outside columns, exceeding its projective
dimension \(qz'-1\). If its support has \(z'\ge e'\), it costs the
full \(be'-kn'\), exceeding \(qn'-e'-1\) since \(gh'>\chi\).
Thus there is no generic mixed-only upper dual.
The actual upper cokernel is identified with the reduced one on the
pure ordinary axes: lift each ordinary Gale output to its scalar
axis on the labels by a right inverse, then subtract it; the
vertical, own \(R\) and mixed equations are unchanged and only the
corresponding ordinary quotient class is shifted. Since both cokernels
have dimension \(\chi\), and these axes surject onto the reduced one,
this is the claimed identification. In particular its unique actual
dual representative depends only on upper multipliers and fixed
markers, not lower ordinary multipliers, in the displayed free
coordinates of \(W\).

If the ordinary \(g\times h'\) part \(B\) of such a dual has rank
\(\kappa>0\), its parameters cost \((g-\kappa)(h'-\kappa)\) and
its projective overhead before that cost is \(\chi-1\). For fixed
lower candidate and fixed upper dual and its multiplier parameters,
annihilating all cross-coefficients on lower labels requires the
affine equation \(C^tB=D_{\rm fixed}\), where \(C\) is the lower
ordinary \(g\times n\) list now freely variable in \(U_Z^g\);
all other terms are fixed. This costs \(\kappa(u-z)\) independent
conditions or is inconsistent. Total projective overhead is at most
\[
 s+\chi-2 -(b-n-q-\kappa)z
             -[(g-\kappa)(h'-\kappa)+\kappa u] <0 .
\]
Indeed \(b-n\ge q+g\) and the bracket is at least \(g u_0>2\alpha\).
All the costs are imposed on the correct successive fibers: first
fix candidates and their supports and rank stratum, enforce the
upper dual annihilation, condition the lower graph equations, then
impose the affine conditions on the remaining lower ordinary lists.
Thus generically any nonzero lower kernel vector reaches the entire
upper cokernel via varying the genuine cross coefficients.

## Realization and assembly

For each prescribed pair of blocks, \(n+n'+1\le b\). In each mixed
row the free effective multipliers \(V_i\) with \(\beta(V_i)=1\)
can be restricted to the nonempty open where \(y_i-V_i\) on
these nodes are independent in \(\ker\beta\) (e.g. witness all \(V_i=y_o\)).
Complete \(I-M_l\) invertibly with \((I-M_l)y_o=g_0\), then free the
marker and intersect simple-spectrum opens as in MODEL. The rank
and transitivity conditions are open on the exact normal/block rank
charts (failure for transitivity is a projective incidence). They
therefore hold on nonempty opens of the common irreducible pair and
block Gale parameter space; all finitely many opens coexist.
An \(e=0\) block is injective by MODEL: \(Q\) variables vanish,
and all \(k+1\) group polynomials have \(u\) roots; the graph scalars
then vanish as well.

In the single global Gale array first take diagonal block Gale rows.
Then include independent upper-row entries on every lower block's
labels. For any fixed nonzero tuple of lower kernel vectors its image
can meet every upper quotient independently (choose any nonzero
source component). Killing it costs total upper deficit across the
independent coefficient groups, at least the total lower kernel
dimension. Since the tuples are projective, their incidence cannot
dominate all the coupling parameters. The resulting Gale array is
full row rank and injective on the sum of the actual normals. This is
full H3 for the stated dimensions, and the pinned small-grid bridge
gives the required official-grid assertion.

**O.** Unrestricted \(a/k\), \(g=0\), and all other normal defects
remain unproved. No finite rank test is used here.
