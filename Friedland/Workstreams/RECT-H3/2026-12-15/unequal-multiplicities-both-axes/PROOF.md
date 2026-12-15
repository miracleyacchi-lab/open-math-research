# Unequal column multiplicities: the exact local threshold beyond both transverse dimensions

Exact target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Research base: 3aa44b72edcc29a43c2a2d8b4f1658f537179418. This is a partial paper theorem over the complex numbers for RECT-H3. The width, the total number of marks, and all three dimensions may vary. No condition of divisibility, parity, or distance of the number of marks from a multiple of a dimension occurs in the **local** theorem. The global application below still needs a block allocation.

## 1. Statement

Let \(a\le b,\ K>b,\ m=1+\lfloor K/b+1/2\rfloor\). Suppose
\[
a\ge64h,\qquad 5m(a+b+2h)\le ah .
\]
In \(a\times b\times h\), \(K\) general full affine Segre tangents and \(T\) additional general third-axis arms span the ambient space if and only if
\[
hT\ge R:=abh-K(a+b+h-2).
\]
For instance the size conditions hold when \(64h\le a\le b\le2a\) and \(h\ge16m\). The constants are for convenience. The dimension inequality is necessary, so take \(T=\lceil R/h\rceil\).

## 2. Actual mixed tests

Write \(X,Y,H^*\) for the three spaces and represent a conormal by \(b\) maps \(G_j:X\to H\), one per basis vector of \(Y\). Indices are cyclic. Set \(d=K-(m-1)b\), so \(|d|\le b/2\). Choose native multiplicities \(s_j\in\{m-2,m-1,m\}\) summing to \(K\): the two outside classes have counts \(\lfloor b/8\rfloor+\max(-d,0)\) and \(\lfloor b/8\rfloor+\max(d,0)\), respectively, and use the remaining columns for the middle class. Every class has at least \(b/9\) columns. A zero class occurs only for \(m=2\), and then has size at most \(b/8\). Here \(m\ge2,\ h>10m,\ b\ge a\ge64h\).

Use the genuine marks
\[
(x_{pi},\ e_p+\delta\alpha_{pi}e_{p+1},\ \lambda_{pi}),\qquad 1\le i\le s_p ,
\]
where the \(\alpha\)'s within a column are distinct, the \(x\)'s are general and the covectors \(\lambda\) on \(H\) full spark. The native limit at \(\delta=0\) has
\[
G_j(X)\subset H_j:=\bigcap_i\ker\lambda_{ji},\quad
G_j(x_{ji})=0,\quad \lambda_{pi}G_j(x_{pi})=0\quad (p\ne j).
\]
In addition, for \(i\ne k\) in column \(p\), evaluate the first-factor variation at mark \(i\) on \(x_{pk}\) and the third-factor variation at mark \(k\) against \(\lambda_{pi}\). Subtraction and division by \(\delta(\alpha_{pi}-\alpha_{pk})\) give
\(\lambda_{pi}G_{p+1}(x_{pk})=0\).
Thus the predecessor contributes \(s_{j-1}\) bundles of \(s_{j-1}\) scalar rows each, including its native rows; all other nonlocal columns contribute individual scalar rows. The remaining count, before any extra tests, is
\[
N_j=(a-s_j)(h-s_j)-(K-s_j)-s_{j-1}(s_{j-1}-1),\qquad \sum_jN_j=R.
\]
We count rows, without assuming independence.

A test primarily at column \(p\) and secondarily at \(j\ne p\) is one true third arm, imposing \(G_p(x)+\varepsilon G_j(x)=0\). After the first limit, it gives in the second limit \(G_p(x)=0\) and all \(s_p\) equations \(\lambda_{pi}G_j(x)=0\) by division by \(\varepsilon\). For \(s_p=0\) simply use the primary alone. These successive limits are sufficient: each new row is a linear combination of existing rows before its limit, so a nonzero full-rank minor persists first for suitable nonzero \(\varepsilon\), then for suitable nonzero \(\delta\).

## 3. Exact weighted rounding

Write \(q_j\) for the number of primary tests at \(j\). Start with \(\lfloor N_j/h\rfloor\), subtract three in every zero class column, and distribute the remaining tests among the positive columns, adding at most two each. Indeed the total still needed is at most \(b+3b/8\) and at least \(7b/8\) columns are available. Thus \(\sum q_j=T\). Put the surplus \(hT-R<h\) into one entry of a nonnegative integer vector \((\sigma_j)\), zero elsewhere. Define
\[
D_j=a-s_j-q_j,\qquad B_j=N_j-(h-s_j)q_j+\sigma_j .
\]
We shall discard \(\sigma_j\) single rows at \(j\); the required total number of scalar secondary rows is then \(B_j\). In particular \(\sum_j B_j=W:=\sum_j s_jq_j\).

Here are useful bounds, with \(\theta_j=N_j/h-q_j\in[-2,4)\):
\[
\tfrac34a\le q_j\le a,\qquad 31m\le D_j\le a/4,\qquad B_j\le ma+5h.
\]
Indeed \(N_j/h\ge a-m(a+b+h+m)/h\ge4a/5\), and
\[
D_j=\frac{K+s_{j-1}(s_{j-1}-1)+s_j(a-s_j-1)}h+\theta_j .
\]
Use \(K\ge b\max(1,m-3/2)\ge bm/2\) for the lower bound and \(K\le bm\) for the upper. Also \(B_j=s_jq_j+h\theta_j+\sigma_j\), so \(B_j\ge ma/5\) if \(s_j>0\) (then \(s_j\ge m/3\)), and \(B_j\ge3h\) otherwise.

For each positive class \(i\) let \(n_i=\#\{j:s_j=i\}\) and \(Q_i=\sum_{s_j=i}q_j\). We need integer counts \(z_{ij}\) of secondary bundles of size \(i\) sent to column \(j\), with
\[
\sum_i i z_{ij}=B_j,\qquad \sum_j z_{ij}=Q_i.
\]
The fractional counts \(z^*_{ij}=Q_i B_j/W\) solve both. If \(m>2\), round the class \(m-2\) down or up preserving its total. For \(m=2\) put this absent class identically zero. Now round class \(m\) to the two adjacent allowed integers in the residue class \(B_j+z_{m-2,j}\pmod {m-1}\), preserving its total. This is possible because the sum of these residues is \(Q_m\) modulo \(m-1\), by the weighted identity. Solve the remaining class \(m-1\) by the weighted equation. The errors are less than \(1,m-1,m+1\), respectively, the last being less than two when \(m=2\).

All resulting counts satisfy
\[
0\le z_{ij}\le 3a n_i/b.
\]
For the lower bound use \(z^*_{ij}\ge B_j/(12m)\) from \(n_i\ge b/9\), \(W\le mab\). This is at least \(a/60\) for a positive target or \(3h/24>2\) for a zero target (where \(m=2\)). For the upper bound \(W\ge3aK/4\) gives
\[
z^*_{ij}\le\frac{m+5/64}{(3/4)\max(1,m-3/2)}\frac{a n_i}{b}\le 2.8\frac{a n_i}{b},
\]
and \(m+1<0.2 a n_i/b\).

## 4. Actual sources and no self-edges

Within a positive class \(i\) distribute the \(z_{ij}\) among the \(n_i\) sources \(p\), with row totals \(q_p\), no self-edges, and edge multiplicities at most five. To see this start with the fractional matrix \(A_{pj}=q_pz_{ij}/Q_i\), with every entry at most \(4a/b\le4\). For each source \(p\), remove its diagonal entry by switches
\[
(p,p),(u,v)\longmapsto(p,v),(u,p)
\]
using all original off-diagonal entries \((u,v)\) with \(u,v\ne p\), proportionally to their original mass. This mass is at least \(Q_i-4n_i-4a\ge Q_i/2\) since \(Q_i\ge 3an_i/4\), \(n_i\ge b/9\) and \(a\ge64h\). The switches for all sources can be applied simultaneously: the total fraction removed from any auxiliary entry is at most \(8n_i/Q_i<1\), and each off-diagonal entry gains at most \(8(3a+a)/Q_i<1\) from its row and column switches. The resulting fractional transport has cap five. Integrality of capacitated bipartite flow gives the claimed integer transport.

## 5. Packing all scalar rows

Fix a column \(j\). Quotient \(X\) by its \(s_j\) native vectors and \(q_j\) primary vectors, leaving dimension \(D=D_j\). Every remaining argument is freely variable in this quotient apart from the deliberate sharing within a bundle: the incoming secondary tests are distinct and none is primary here. Sources other than \(j,j-1\) supply a single occurrence of each native label. After dropping the allowed \(\sigma_j\) single rows the number left is
\[
S=K-s_j-s_{j-1}-\sigma_j\ge bm/2-2m-h\ge0.48bm.
\]
The remaining rows are bundles: each secondary from source \(p\) uses the whole set of \(s_p\) labels, and the predecessor contributes another \(s_{j-1}\) such bundles. Together with the singles their total number of scalar rows is precisely \((h-s_j)D\) by the definition of \(B_j\).

Use \(D\) bins of capacity \(h-s_j\). Place bundles cyclically in order of decreasing size, keeping each source consecutive among ties. No label repeats in a bin, since each source has at most \(5+m<D\) bundles. The maximum and minimum loads differ by at most \(m\): pad the sorted sequence with zeros to complete a cycle and bound the sum of the first-to-last drops in its consecutive cycles by the total drop. Since \(S/D\ge m\), no bin overflows, and its remaining capacity is at most \(S/D+m\).

A single row is forbidden only in the at most five bins containing a bundle from its source. Hall's condition holds with the available capacities. A set of single rows with no common forbidden bin sees all \(S\) slots. Otherwise every one of their distinct labels occurs in a common forbidden bin, so the set has size at most \(h\); its union of allowed bins still has capacity at least \(S-5(S/D+m)>h\), since \(D\ge62,\ S\ge0.48bm,\ b\ge64h,\ m<h/10\). This proves the packing.

Specialize the argument of each bundle or single to the basis vector indexed by its bin. There are \(h-s_j\) distinct labels in every bin, independent upon restriction to \(H_j\) by full spark including the \(s_j\) omitted labels. Hence \(G_j=0\). This construction may be made separately for each \(j\) to prove a nonempty rank open: all these opens intersect on the common irreducible parameter space, so there is no assumption of independent copies of an argument shared between columns. This completes the local proof.

## 6. Global application and an uneven perfect family

In the strict RECT-H3 domain let \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r\). If \(h\mid c\) and \(hE\le KL,\ cK\le hr\) with the theorem's hypotheses, use \(c/h\) independent output blocks with \(K\) owners per block, padding spare labels arbitrarily. Each block has \(r-K\) extra arms, sufficient by the first inequality. Separate nonempty rank opens intersect in the space of shared labelled factors. First and second variations stay within a block and third variations are available separately in every block. Thus the full tangent span follows; a nonzero maximal minor of degree at most \(2abc\) gives fixed integral factors in \(\{0,\ldots,2abc\}\) by successive univariate interpolation.

For every odd integer \(h\ge129\), set
\[
a=66h+6,\quad b=68h-4,\quad K=88h+8,\quad t=51h-137,\quad c=ht .
\]
Then \(a\le b<c<(a-1)(b-1)\), \(m=2\), \(L=134h\) and \(ab=K(t+134)\), so the perfect rank is \(r=Kt\) and both block inequalities are equalities. No axis divides \(r\): \(r/c=88+8/h\) has reduced denominator \(h\), \(r/a=b-536/3\), and \(r/b=a-134K/b\) with \(173<134K/b<174\). In particular a disjoint split on the last axis at perfect count cannot keep the marks within either transverse dimension: each block must have width a multiple of \(h\) and at least \(K>b\) owners. The dense unequal sufficient condition on that axis also fails since \(88\cdot87<L\). This comparison is with specific criteria, not a claim that no other method can treat the example. The proof does not establish all of RECT-H3.
