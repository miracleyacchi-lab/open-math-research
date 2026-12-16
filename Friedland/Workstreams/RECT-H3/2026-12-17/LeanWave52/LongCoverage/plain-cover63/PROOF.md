# FORTYEIGHT: the ordinary-plane cover suffices for the residual boxes

**Scope.** This is a cover simplification, not a Lean formalization of FORTYEIGHT. All assertions concerning the final rank are relative to the geometric implications of the cited paper. The cover calculation itself uses exact rational inequalities only.

## M. Reduction of the necessary box types

In the residual part of FORTYEIGHT put
\[
48\le a\le64,\quad 1\le X=b/a<400,\quad L=a+b-2,\quad c>L,
\quad E=ab-\left\lceil abc/(L+c)\right\rceil>3b.
\]
Here and below the first axis and the layer are integers. Let \(Q=E/L\), \(s=\lfloor Q\rfloor\).
The reductions for nonnegative and equality budgets are used **before** this box argument:
\[
 2s+1\le a,\qquad 0<Y=E-sL<L-s(s+1).
\]
For \(X\ge4\) assume \(3(c-L)>b\), the complement of the previously dispatched short gaps and HALL_WINDOW. Since \(L\le2b\), we have \(Q>3/2\) and hence \(1\le s\le31\), and \(s<Q<s+1\).

Use the same nine closed aspect intervals with successive endpoints
\(1,2,4,8,16,32,64,128,256,400\)
and all 31 layers. Every step of the original aspect/axis recursion covers its parent: an aspect interval is split at its rational midpoint and a first-axis integer interval at its integer midpoint. The recursion is used verbatim to identify the 1,439 leaves before the two special ratio subdivisions. The 934 leaves other than mixedL, Q_split and low_split are retained. So are the five low_split leaves, each split in two at \(8/5\). The other 500 leaves are replaced by the following rule, with specific cut locations in cuts.tsv:

* Split an integer interval \([a_-,a_+]\) at \(m\) into \([a_-,m]\) and \([m+1,a_+]\), \(a_-\le m<a_+\); or
* replace \((s,s+1]\) by successive intervals \((d_i,d_{i+1}]\), \(s=d_0<d_1<\cdots<d_k=s+1\).

These unions contain all the original parameters. In particular, equality with any inserted rational cut belongs to the preceding piece. Aspect cuts may share an endpoint; this costs no coverage. To see why the empty-interval convention in the frozen box function still applies, on an aspect interval \([x,z]\) one has
\[
 Q>\frac{3b}{L}=\frac{3}{1+(1-2/a)/X}\ge
 \frac{3}{1+(1-2/a_+)/x}.
\]
Together with \(Q>d_i\) and \(Q>s\) this gives the strict lower bound used in the code. The unchanged natural and canonical caps bound \(Q\) above: writing \(D=c-L\), \(D_0=1/3\) if \(x\ge4\) and 0 otherwise,
\[
 Q\le\frac{ab}{L+c}=\frac{a}{2(1+(1-2/a)/X)+D/b}
 \le\frac{a_+}{2(1+(1-2/a_-)/z)+D_0},
 \qquad Q<s+1-\frac{s(s+1)}{a_+(1+z)-2}.
\]
Also \(Q\le d_{i+1}\). Thus a lower bound at least the upper bound makes the subinterval empty, including for the new rational endpoints.

For every nonempty child, the **unmodified** function box selects one of wide, folded, submersion or mixed. The last is the original full-plane test with \((u,k_*)=(0,0)\), not the extended branch with \((u,k_*)=(2,(x-1)/2)\). Therefore the mixed long-singleton selection of FORTYEIGHT §2 is not required **as an exit in this residual comparison**. This does not remove dependencies on earlier results in other branches. In particular the full-plane mixed product, the balanced contact projection, and the geometric construction in the width and folded exits are not proved by this computation.

## C. Verification and size

The original box function verifies the following counts (assertions enabled; see REPLAY.md).

* Original: 1,439 high-level leaves, expanding to \(1439+5+396\cdot15=7384\) comparisons.
* The 104 mixedL leaves each split once, 62 along the ratio and 42 along the first axis. Their 208 children are 137 mixed, 66 wide and 5 empty.
* The 396 Q_split leaves, formerly 16 pieces each, become 391 two-piece, four three-piece and one four-piece subdivisions. Their total is \(782+12+4=798\).
* Final: \(934+10+208+798=1950\) comparisons, of which 93 empty, 479 wide, 30 folded, 568 submersion, 780 mixed and **zero mixedL**.

This is a reduction of 5,434 terminal comparisons, not a proportional bound for eventual Lean checker time. It is not an assertion that the partition is minimal.

## O. Remaining work

Prove the geometric implications of all retained tests and their input reductions in Lean, verify each rational witness there, and connect the resulting span proofs through the original integer grid. This certificate alone supplies neither PaperInputs.largeFirst nor H3.
